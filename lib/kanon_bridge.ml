(* Bidirectional bridge between CN [IndexTerms.t] and the Kanon-generated
   Lean-verified BV/Bool module ([Kanon_bv]).

   Soundness invariants:
   - All CN [Bits (_, w)] arithmetic wraps modulo 2^w (no UB on overflow), so
     [Add], [Sub], [Mul] use [checked = { signed = false; unsigned = false }]
     and [Neg] uses [checked = false].
   - Kanon's [Div] and [Rem] require a [TNonzero] divisor (and [aux_lt_zero]
     on [Div]/[Rem]/[Mod] assumes non-zero divisor), so [Div], [Rem], and [Mod]
     are only translated into Kanon when the divisor simplifies to a concrete
     non-zero bit-vector literal; otherwise the division node is treated as an
     opaque atom.
   - Sign-sensitive operations ([Div], [Rem], [Mod], [ShiftRight], [LT], [LE],
     [Cast]/[WrapI] widening) carry CN's [BaseTypes.sign] explicitly into Kanon
     and coerce operand types back to the exact signedness on decode. *)

module IT = IndexTerms
module BT = BaseTypes
module KT = Kanon_bv.Types
module KR = Kanon_bv.Rules
module KB = KR.Bool
module KBv = KR.Bv
module KVar = KR.Var

type atom_tbl =
  { mutable to_id : int SolverOpt.ITMap.t;
    from_id : (int, IT.t) Hashtbl.t;
    mutable next_id : int
  }

let create_tbl () =
  { to_id = SolverOpt.ITMap.empty; from_id = Hashtbl.create 16; next_id = 0 }


let intern_atom tbl (it : IT.t) (kty : KT.ty) : KT.t =
  match SolverOpt.ITMap.find_opt it tbl.to_id with
  | Some id -> KVar.mk_var id kty
  | None ->
    let id = tbl.next_id in
    tbl.next_id <- id + 1;
    tbl.to_id <- SolverOpt.ITMap.add it id tbl.to_id;
    Hashtbl.add tbl.from_id id it;
    KVar.mk_var id kty


let is_bv_or_bool = function
  | BT.Bool -> true
  | BT.Bits (_, w) when w > 0 -> true
  | _ -> false


let kty_of_bt = function
  | BT.Bool -> Some KT.TBool
  | BT.Bits (_, w) when w > 0 -> Some (KT.TBitVector w)
  | _ -> None


let is_nonzero_lit (k : KT.t) : bool =
  match k.kind with
  | KT.BitVec (z, _) -> not (Z.equal z Z.zero)
  | _ -> false


let width_of_k (k : KT.t) : int =
  match k.ty with
  | KT.TBitVector w -> w
  | KT.TBool -> assert false


let coerce_bv_sign loc (target_sign : BT.sign) (it : IT.t) : IT.t =
  match IT.get_bt it with
  | BT.Bits (s, w) ->
    if BT.equal_sign s target_sign then
      it
    else (
      let bt = BT.Bits (target_sign, w) in
      Terms.IT (Terms.Cast (bt, it), bt, loc))
  | _ -> assert false


let rec preferred_sign tbl (k : KT.t) : BT.sign =
  match k.kind with
  | KT.Var id ->
    (match IT.get_bt (Hashtbl.find tbl.from_id id) with
     | BT.Bits (s, _) -> s
     | _ -> BT.Unsigned)
  | KT.Op2 ((KT.Div true | KT.Rem true | KT.Mod | KT.AShr), _, _) -> BT.Signed
  | KT.Op2 ((KT.Div false | KT.Rem false | KT.LShr), _, _) -> BT.Unsigned
  | KT.Op1 (KT.BvExtend (s, _), _) -> if s then BT.Signed else BT.Unsigned
  | KT.Op2 ((KT.Add _ | KT.Sub _ | KT.Mul _ | KT.BitAnd | KT.BitOr | KT.BitXor | KT.Shl), l, r)
    ->
    (match l.kind with
     | KT.BitVec _ -> preferred_sign tbl r
     | _ -> preferred_sign tbl l)
  | KT.Op1 ((KT.BvNot | KT.Neg _), x) -> preferred_sign tbl x
  | _ -> BT.Unsigned


let kanon_comm_enabled : bool =
  let x = KVar.mk_var 0 KT.TBool in
  let y = KVar.mk_var 1 KT.TBool in
  KT.equal_t (KB.and_ x y) (KB.and_ y x)


let kanon_eq_same_enabled : bool =
  let x = KVar.mk_var 0 KT.TBool in
  KT.equal_t (KB.eq x x) KB.v_true


let kanon_ite_const_enabled : bool =
  let x = KVar.mk_var 0 KT.TBool in
  let y = KVar.mk_var 1 KT.TBool in
  KT.equal_t (KB.ite KB.v_true x y) x


let kanon_extract_full_enabled : bool =
  let x = KVar.mk_var 0 (KT.TBitVector 8) in
  KT.equal_t (KBv.extract Z.zero (Z.of_int 7) x) x


let kanon_const_fold_enabled : bool =
  KT.equal_t (KB.not_ KB.v_true) KB.v_false


let rules_enabled () : bool =
  kanon_comm_enabled
  || kanon_eq_same_enabled
  || kanon_ite_const_enabled
  || kanon_extract_full_enabled
  || kanon_const_fold_enabled


let order_comm_pair a b =
  if not kanon_comm_enabled then
    (a, b)
  else (
    match (IT.is_const a, IT.is_const b) with
    | Some _, None -> (b, a)
    | _ -> (a, b))


let order_eq_pair a b =
  if not kanon_comm_enabled then
    (a, b)
  else (
    match (IT.is_sym a, IT.is_sym b) with
    | None, Some _ -> (b, a)
    | Some _, None -> (a, b)
    | _ -> order_comm_pair a b)


let rec of_kanon tbl loc (target_bt : BT.t) (k : KT.t) : IT.t =
  match k.kind with
  | KT.Bool b -> IT.bool_ b loc
  | KT.Var id ->
    let orig = Hashtbl.find tbl.from_id id in
    (match target_bt with
     | BT.Bits (target_sign, _) -> coerce_bv_sign loc target_sign orig
     | BT.Bool -> orig
     | _ -> assert false)
  | KT.BitVec (z, w) ->
    (match target_bt with
     | BT.Bits (sign, w') when w = w' ->
       let z' = BT.normalise_to_range (sign, w) z in
       Terms.IT (Terms.Const (Terms.Bits ((sign, w), z')), target_bt, loc)
     | _ -> assert false)
  | KT.Op1 (KT.Not, a) ->
    Terms.IT (Terms.Unop (Terms.Not, of_kanon tbl loc BT.Bool a), BT.Bool, loc)
  | KT.Op1 (KT.BvOfBool n, b) ->
    let sign = match target_bt with BT.Bits (s, _) -> s | _ -> assert false in
    let bt = BT.Bits (sign, n) in
    let b_it = of_kanon tbl loc BT.Bool b in
    let one_it =
      Terms.IT (Terms.Const (Terms.Bits ((sign, n), BT.normalise_to_range (sign, n) Z.one)), bt, loc)
    in
    let zero_it = Terms.IT (Terms.Const (Terms.Bits ((sign, n), Z.zero)), bt, loc) in
    Terms.IT (Terms.ITE (b_it, one_it, zero_it), bt, loc)
  | KT.Op1 (KT.BvExtract (from_, to_), x) ->
    let out_w = to_ - from_ + 1 in
    let target_sign = match target_bt with BT.Bits (s, _) -> s | _ -> assert false in
    let src_w = width_of_k x in
    let out_bt = BT.Bits (target_sign, out_w) in
    if from_ = 0 && out_w = src_w then
      of_kanon tbl loc out_bt x
    else if from_ = 0 then (
      let x_it = of_kanon tbl loc (BT.Bits (preferred_sign tbl x, src_w)) x in
      Terms.IT (Terms.Cast (out_bt, x_it), out_bt, loc))
    else (
      let u_bt = BT.Bits (BT.Unsigned, src_w) in
      let x_u = of_kanon tbl loc u_bt x in
      let sh_it =
        Terms.IT (Terms.Const (Terms.Bits ((BT.Unsigned, src_w), Z.of_int from_)), u_bt, loc)
      in
      let shifted = Terms.IT (Terms.Binop (Terms.ShiftRight, x_u, sh_it), u_bt, loc) in
      Terms.IT (Terms.Cast (out_bt, shifted), out_bt, loc))
  | KT.Op1 (KT.BvExtend (ext_signed, by), x) ->
    let target_sign = match target_bt with BT.Bits (s, _) -> s | _ -> assert false in
    let src_w = width_of_k x in
    let src_sign = if ext_signed then BT.Signed else BT.Unsigned in
    let x_it = of_kanon tbl loc (BT.Bits (src_sign, src_w)) x in
    let out_bt = BT.Bits (target_sign, src_w + by) in
    Terms.IT (Terms.Cast (out_bt, x_it), out_bt, loc)
  | KT.Op1 (KT.BvNot, x) ->
    Terms.IT (Terms.Unop (Terms.BW_Compl, of_kanon tbl loc target_bt x), target_bt, loc)
  | KT.Op1 (KT.Neg _, x) ->
    Terms.IT (Terms.Unop (Terms.Negate, of_kanon tbl loc target_bt x), target_bt, loc)
  | KT.Op2 (KT.And, a, b) ->
    let a_it = of_kanon tbl loc BT.Bool a in
    let b_it = of_kanon tbl loc BT.Bool b in
    let a_it, b_it = order_comm_pair a_it b_it in
    Terms.IT (Terms.Binop (Terms.And, a_it, b_it), BT.Bool, loc)
  | KT.Op2 (KT.Or, a, b) ->
    let a_it = of_kanon tbl loc BT.Bool a in
    let b_it = of_kanon tbl loc BT.Bool b in
    let a_it, b_it = order_comm_pair a_it b_it in
    Terms.IT (Terms.Binop (Terms.Or, a_it, b_it), BT.Bool, loc)
  | KT.Op2 (KT.Eq, a, b) ->
    let a_it, b_it =
      match a.ty with
      | KT.TBool -> (of_kanon tbl loc BT.Bool a, of_kanon tbl loc BT.Bool b)
      | KT.TBitVector w ->
        let s =
          match a.kind with
          | KT.BitVec _ -> preferred_sign tbl b
          | _ -> preferred_sign tbl a
        in
        let bt = BT.Bits (s, w) in
        (of_kanon tbl loc bt a, of_kanon tbl loc bt b)
    in
    let a_it, b_it = order_eq_pair a_it b_it in
    Terms.IT (Terms.Binop (Terms.EQ, a_it, b_it), BT.Bool, loc)
  | KT.Op2 (KT.Add _, a, b) ->
    let a_it, b_it =
      order_comm_pair (of_kanon tbl loc target_bt a) (of_kanon tbl loc target_bt b)
    in
    Terms.IT (Terms.Binop (Terms.Add, a_it, b_it), target_bt, loc)
  | KT.Op2 (KT.Sub _, a, b) ->
    Terms.IT
      ( Terms.Binop (Terms.Sub, of_kanon tbl loc target_bt a, of_kanon tbl loc target_bt b),
        target_bt,
        loc )
  | KT.Op2 (KT.Mul _, a, b) ->
    let a_it, b_it =
      order_comm_pair (of_kanon tbl loc target_bt a) (of_kanon tbl loc target_bt b)
    in
    Terms.IT (Terms.Binop (Terms.Mul, a_it, b_it), target_bt, loc)
  | KT.Op2 (KT.Div signed, a, b) ->
    let target_sign, w =
      match target_bt with BT.Bits (s, w) -> (s, w) | _ -> assert false
    in
    let op_bt = BT.Bits ((if signed then BT.Signed else BT.Unsigned), w) in
    let res =
      Terms.IT
        ( Terms.Binop (Terms.Div, of_kanon tbl loc op_bt a, of_kanon tbl loc op_bt b),
          op_bt,
          loc )
    in
    coerce_bv_sign loc target_sign res
  | KT.Op2 (KT.Rem signed, a, b) ->
    let target_sign, w =
      match target_bt with BT.Bits (s, w) -> (s, w) | _ -> assert false
    in
    let op_bt = BT.Bits ((if signed then BT.Signed else BT.Unsigned), w) in
    let res =
      Terms.IT
        ( Terms.Binop (Terms.Rem, of_kanon tbl loc op_bt a, of_kanon tbl loc op_bt b),
          op_bt,
          loc )
    in
    coerce_bv_sign loc target_sign res
  | KT.Op2 (KT.Mod, a, b) ->
    let target_sign, w =
      match target_bt with BT.Bits (s, w) -> (s, w) | _ -> assert false
    in
    let op_bt = BT.Bits (BT.Signed, w) in
    let res =
      Terms.IT
        ( Terms.Binop (Terms.Mod, of_kanon tbl loc op_bt a, of_kanon tbl loc op_bt b),
          op_bt,
          loc )
    in
    coerce_bv_sign loc target_sign res
  | KT.Op2 (KT.Lt signed, a, b) ->
    let w = width_of_k a in
    let op_bt = BT.Bits ((if signed then BT.Signed else BT.Unsigned), w) in
    Terms.IT
      ( Terms.Binop (Terms.LT, of_kanon tbl loc op_bt a, of_kanon tbl loc op_bt b),
        BT.Bool,
        loc )
  | KT.Op2 (KT.Leq signed, a, b) ->
    let w = width_of_k a in
    let op_bt = BT.Bits ((if signed then BT.Signed else BT.Unsigned), w) in
    Terms.IT
      ( Terms.Binop (Terms.LE, of_kanon tbl loc op_bt a, of_kanon tbl loc op_bt b),
        BT.Bool,
        loc )
  | KT.Op2 (KT.BitAnd, a, b) ->
    let a_it, b_it =
      order_comm_pair (of_kanon tbl loc target_bt a) (of_kanon tbl loc target_bt b)
    in
    Terms.IT (Terms.Binop (Terms.BW_And, a_it, b_it), target_bt, loc)
  | KT.Op2 (KT.BitOr, a, b) ->
    let a_it, b_it =
      order_comm_pair (of_kanon tbl loc target_bt a) (of_kanon tbl loc target_bt b)
    in
    Terms.IT (Terms.Binop (Terms.BW_Or, a_it, b_it), target_bt, loc)
  | KT.Op2 (KT.BitXor, a, b) ->
    let a_it, b_it =
      order_comm_pair (of_kanon tbl loc target_bt a) (of_kanon tbl loc target_bt b)
    in
    Terms.IT (Terms.Binop (Terms.BW_Xor, a_it, b_it), target_bt, loc)
  | KT.Op2 (KT.Shl, a, b) ->
    Terms.IT
      ( Terms.Binop
          (Terms.ShiftLeft, of_kanon tbl loc target_bt a, of_kanon tbl loc target_bt b),
        target_bt,
        loc )
  | KT.Op2 (KT.LShr, a, b) ->
    let target_sign, w =
      match target_bt with BT.Bits (s, w) -> (s, w) | _ -> assert false
    in
    let u_bt = BT.Bits (BT.Unsigned, w) in
    let res =
      Terms.IT
        ( Terms.Binop (Terms.ShiftRight, of_kanon tbl loc u_bt a, of_kanon tbl loc u_bt b),
          u_bt,
          loc )
    in
    coerce_bv_sign loc target_sign res
  | KT.Op2 (KT.AShr, a, b) ->
    let target_sign, w =
      match target_bt with BT.Bits (s, w) -> (s, w) | _ -> assert false
    in
    let s_bt = BT.Bits (BT.Signed, w) in
    let res =
      Terms.IT
        ( Terms.Binop (Terms.ShiftRight, of_kanon tbl loc s_bt a, of_kanon tbl loc s_bt b),
          s_bt,
          loc )
    in
    coerce_bv_sign loc target_sign res
  | KT.Op2 (KT.BvConcat, hi, lo) ->
    let target_sign, w =
      match target_bt with BT.Bits (s, w) -> (s, w) | _ -> assert false
    in
    let w_hi = width_of_k hi in
    let w_lo = width_of_k lo in
    let u_bt = BT.Bits (BT.Unsigned, w) in
    let hi_u =
      Terms.IT (Terms.Cast (u_bt, of_kanon tbl loc (BT.Bits (BT.Unsigned, w_hi)) hi), u_bt, loc)
    in
    let lo_u =
      Terms.IT (Terms.Cast (u_bt, of_kanon tbl loc (BT.Bits (BT.Unsigned, w_lo)) lo), u_bt, loc)
    in
    let sh_it =
      Terms.IT (Terms.Const (Terms.Bits ((BT.Unsigned, w), Z.of_int w_lo)), u_bt, loc)
    in
    let hi_shifted = Terms.IT (Terms.Binop (Terms.ShiftLeft, hi_u, sh_it), u_bt, loc) in
    let combined = Terms.IT (Terms.Binop (Terms.BW_Or, hi_shifted, lo_u), u_bt, loc) in
    coerce_bv_sign loc target_sign combined
  | KT.Op3 (KT.Ite, c, t, e) ->
    Terms.IT
      ( Terms.ITE
          ( of_kanon tbl loc BT.Bool c,
            of_kanon tbl loc target_bt t,
            of_kanon tbl loc target_bt e ),
        target_bt,
        loc )
  | KT.OpN (KT.Distinct, xs) ->
    let rec pairs = function
      | [] | [ _ ] -> []
      | x :: rest -> List.map (fun y -> (x, y)) rest @ pairs rest
    in
    let neqs =
      List.map
        (fun (x, y) ->
           let eq_k = KT.node (KT.Op2 (KT.Eq, x, y)) KT.TBool in
           Terms.IT (Terms.Unop (Terms.Not, of_kanon tbl loc BT.Bool eq_k), BT.Bool, loc))
        (pairs xs)
    in
    (match neqs with
     | [] -> IT.bool_ true loc
     | x :: rest ->
       List.fold_left (fun acc y -> Terms.IT (Terms.Binop (Terms.And, acc, y), BT.Bool, loc)) x rest)
  | KT.Op2 ((KT.AddOvf _ | KT.SubOvf _ | KT.MulOvf _), _, _) -> assert false


let rec to_kanon tbl (it : IT.t) : KT.t =
  let bt = IT.get_bt it in
  let loc = IT.get_loc it in
  let fallback () =
    match kty_of_bt bt with
    | Some kty -> intern_atom tbl it kty
    | None -> assert false
  in
  let cast_bv ~from_sign ~from_w ~to_w a =
    if to_w = from_w && not kanon_extract_full_enabled then
      fallback ()
    else (
      let ka = to_kanon tbl a in
      if to_w = from_w then
        ka
      else if to_w < from_w then
        KBv.extract Z.zero (Z.of_int (to_w - 1)) ka
      else
        KBv.bv_extend (BT.equal_sign from_sign BT.Signed) (Z.of_int (to_w - from_w)) ka)
  in
  match (IT.get_term it, bt) with
  | Terms.Const (Terms.Bool b), BT.Bool -> KB.mk_bool b
  | Terms.Const (Terms.Bits ((_, w), z)), BT.Bits (_, w') when w > 0 && w = w' ->
    KBv.mk_masked (Z.of_int w) z
  | Terms.Unop (Terms.Not, a), BT.Bool -> KB.not_ (to_kanon tbl a)
  | Terms.Binop (Terms.And, a, b), BT.Bool -> KB.and_ (to_kanon tbl a) (to_kanon tbl b)
  | Terms.Binop (Terms.Or, a, b), BT.Bool -> KB.or_ (to_kanon tbl a) (to_kanon tbl b)
  | Terms.Binop (Terms.Implies, a, b), BT.Bool ->
    KB.or_ (KB.not_ (to_kanon tbl a)) (to_kanon tbl b)
  | Terms.ITE (c, t, e), _ when is_bv_or_bool bt ->
    KB.ite (to_kanon tbl c) (to_kanon tbl t) (to_kanon tbl e)
  | Terms.Binop (Terms.EQ, a, b), BT.Bool ->
    (match (IT.get_bt a, IT.get_bt b) with
     | BT.Bool, BT.Bool -> KB.eq (to_kanon tbl a) (to_kanon tbl b)
     | BT.Bits (_, w1), BT.Bits (_, w2) when w1 > 0 && w1 = w2 ->
       KB.eq (to_kanon tbl a) (to_kanon tbl b)
     | _ -> if kanon_eq_same_enabled && IT.equal a b then KB.v_true else fallback ())
  | Terms.Binop (Terms.LT, a, b), BT.Bool ->
    (match (IT.get_bt a, IT.get_bt b) with
     | BT.Bits (s1, w1), BT.Bits (s2, w2) when w1 > 0 && w1 = w2 && BT.equal_sign s1 s2 ->
       KBv.lt (BT.equal_sign s1 BT.Signed) (to_kanon tbl a) (to_kanon tbl b)
     | _ -> fallback ())
  | Terms.Binop (Terms.LE, a, b), BT.Bool ->
    (match (IT.get_bt a, IT.get_bt b) with
     | BT.Bits (s1, w1), BT.Bits (s2, w2) when w1 > 0 && w1 = w2 && BT.equal_sign s1 s2 ->
       KBv.leq (BT.equal_sign s1 BT.Signed) (to_kanon tbl a) (to_kanon tbl b)
     | _ -> fallback ())
  | Terms.Unop (Terms.Negate, a), BT.Bits (_, w) when w > 0 ->
    KBv.neg false (to_kanon tbl a)
  | Terms.Unop (Terms.BW_Compl, a), BT.Bits (_, w) when w > 0 ->
    KBv.bv_not (to_kanon tbl a)
  | Terms.Binop (Terms.Add, a, b), BT.Bits (_, w) when w > 0 ->
    KBv.add KBv.unchecked (to_kanon tbl a) (to_kanon tbl b)
  | Terms.Binop (Terms.Sub, a, b), BT.Bits (_, w) when w > 0 ->
    KBv.sub KBv.unchecked (to_kanon tbl a) (to_kanon tbl b)
  | Terms.Binop (Terms.Mul, a, b), BT.Bits (_, w) when w > 0 ->
    KBv.mul KBv.unchecked (to_kanon tbl a) (to_kanon tbl b)
  | Terms.Binop (Terms.Div, a, b), BT.Bits (sign, w) when w > 0 ->
    let ka = to_kanon tbl a in
    let kb = to_kanon tbl b in
    if is_nonzero_lit kb then
      KBv.div (BT.equal_sign sign BT.Signed) ka kb
    else (
      let it' =
        Terms.IT (Terms.Binop (Terms.Div, of_kanon tbl loc bt ka, of_kanon tbl loc bt kb), bt, loc)
      in
      intern_atom tbl it' (KT.TBitVector w))
  | Terms.Binop (Terms.Rem, a, b), BT.Bits (sign, w) when w > 0 ->
    let ka = to_kanon tbl a in
    let kb = to_kanon tbl b in
    if is_nonzero_lit kb then
      KBv.rem (BT.equal_sign sign BT.Signed) ka kb
    else (
      let it' =
        Terms.IT (Terms.Binop (Terms.Rem, of_kanon tbl loc bt ka, of_kanon tbl loc bt kb), bt, loc)
      in
      intern_atom tbl it' (KT.TBitVector w))
  | Terms.Binop (Terms.Mod, a, b), BT.Bits (sign, w) when w > 0 ->
    let ka = to_kanon tbl a in
    let kb = to_kanon tbl b in
    if is_nonzero_lit kb then
      if BT.equal_sign sign BT.Signed then
        KBv.mod_ ka kb
      else
        KBv.rem false ka kb
    else (
      let it' =
        Terms.IT (Terms.Binop (Terms.Mod, of_kanon tbl loc bt ka, of_kanon tbl loc bt kb), bt, loc)
      in
      intern_atom tbl it' (KT.TBitVector w))
  | Terms.Binop (Terms.BW_And, a, b), BT.Bits (_, w) when w > 0 ->
    KBv.bit_and (to_kanon tbl a) (to_kanon tbl b)
  | Terms.Binop (Terms.BW_Or, a, b), BT.Bits (_, w) when w > 0 ->
    KBv.bit_or (to_kanon tbl a) (to_kanon tbl b)
  | Terms.Binop (Terms.BW_Xor, a, b), BT.Bits (_, w) when w > 0 ->
    KBv.bit_xor (to_kanon tbl a) (to_kanon tbl b)
  | Terms.Binop (Terms.ShiftLeft, a, b), BT.Bits (_, w) when w > 0 ->
    KBv.shl (to_kanon tbl a) (to_kanon tbl b)
  | Terms.Binop (Terms.ShiftRight, a, b), BT.Bits (sign, w) when w > 0 ->
    if BT.equal_sign sign BT.Signed then
      KBv.ashr (to_kanon tbl a) (to_kanon tbl b)
    else
      KBv.lshr (to_kanon tbl a) (to_kanon tbl b)
  | Terms.Cast (BT.Bits (_, to_w), a), BT.Bits (_, w) when to_w > 0 && to_w = w ->
    (match IT.get_bt a with
     | BT.Bits (from_sign, from_w) when from_w > 0 -> cast_bv ~from_sign ~from_w ~to_w a
     | _ -> fallback ())
  | Terms.WrapI (ity, a), BT.Bits (_, w) when w > 0 ->
    (match (IT.get_bt a, Memory.bt_of_sct (Sctypes.Integer ity)) with
     | BT.Bits (from_sign, from_w), BT.Bits (_, to_w) when from_w > 0 && to_w = w ->
       cast_bv ~from_sign ~from_w ~to_w a
     | _ -> fallback ())
  | _ -> fallback ()


let is_trivial_leaf (it : IT.t) : bool =
  match IT.get_term it with
  | Terms.Const _ | Terms.Sym _ -> true
  | _ -> false


let rec simplify_bv_bool (it : IT.t) : IT.t =
  if is_trivial_leaf it then
    it
  else (
    let bt = IT.get_bt it in
    let loc = IT.get_loc it in
    match (IT.get_term it, bt) with
    | Terms.Binop (Terms.Implies, a, b), BT.Bool ->
      (* Preserve top-level [Implies] shape unless Kanon actually eliminates it. *)
      let tbl = create_tbl () in
      let k = to_kanon tbl it in
      (match k.kind with
       | KT.Op2 (KT.Or, _, _) ->
         let a' = simplify_bv_bool a in
         let b' = simplify_bv_bool b in
         if IT.equal a a' && IT.equal b b' then
           it
         else
           Terms.IT (Terms.Binop (Terms.Implies, a', b'), BT.Bool, loc)
       | _ ->
         let res = of_kanon tbl loc bt k in
         if not (IT.equal it res) then (
           SolverOpt.Stats.inc SolverOpt.Stats.kanon_rewrites;
           res)
         else
           it)
    | _ ->
      let tbl = create_tbl () in
      let k = to_kanon tbl it in
      let res = of_kanon tbl loc bt k in
      if not (IT.equal it res) then (
        SolverOpt.Stats.inc SolverOpt.Stats.kanon_rewrites;
        res)
      else
        it)


let rec simplify (it : IT.t) : IT.t =
  if is_trivial_leaf it then
    it
  else (
    let bt = IT.get_bt it in
    if is_bv_or_bool bt then
      simplify_bv_bool it
    else (
      let loc = IT.get_loc it in
      match IT.get_term it with
      | Terms.ArrayShift { base; ct; index } ->
        let base' = simplify base in
        let index' = simplify index in
        if IT.equal base base' && IT.equal index index' then
          it
        else
          Terms.IT (Terms.ArrayShift { base = base'; ct; index = index' }, bt, loc)
      | Terms.ITE (c, t, e) ->
        let c' = simplify c in
        let t' = simplify t in
        let e' = simplify e in
        (match IT.get_term c' with
         | Terms.Const (Terms.Bool true) when kanon_ite_const_enabled ->
           SolverOpt.Stats.inc SolverOpt.Stats.kanon_rewrites;
           t'
         | Terms.Const (Terms.Bool false) when kanon_ite_const_enabled ->
           SolverOpt.Stats.inc SolverOpt.Stats.kanon_rewrites;
           e'
         | _ ->
           if IT.equal c c' && IT.equal t t' && IT.equal e e' then
             it
           else
             Terms.IT (Terms.ITE (c', t', e'), bt, loc))
      | Terms.MapGet (m, idx) ->
        let m' = simplify m in
        let idx' = simplify idx in
        if IT.equal m m' && IT.equal idx idx' then
          it
        else
          Terms.IT (Terms.MapGet (m', idx'), bt, loc)
      | Terms.MapSet (m, idx, v) ->
        let m' = simplify m in
        let idx' = simplify idx in
        let v' = simplify v in
        if IT.equal m m' && IT.equal idx idx' && IT.equal v v' then
          it
        else
          Terms.IT (Terms.MapSet (m', idx', v'), bt, loc)
      | _ -> it))
