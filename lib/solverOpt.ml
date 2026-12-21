module IT = IndexTerms
module LC = LogicalConstraints
module BT = BaseTypes
module ITMap = Map.Make (IT)
module ITSet = Set.Make (IT)

let env_flag ?(default = false) name =
  match Sys.getenv_opt name with
  | Some ("1" | "true" | "TRUE" | "yes") -> true
  | Some ("0" | "false" | "FALSE" | "no") -> false
  | _ -> default


let opt_left_unsat = env_flag "CN_OPT_LEFT_UNSAT"

let opt_alpha_cache = env_flag "CN_OPT_ALPHA_CACHE"

let opt_cache = env_flag "CN_OPT_CACHE" || opt_alpha_cache

let opt_coi = env_flag "CN_OPT_COI"

let opt_reset = env_flag "CN_OPT_RESET"

let opt_simp = env_flag "CN_OPT_SIMP"

let opt_kanon = env_flag "CN_OPT_KANON"

let opt_eq = env_flag "CN_OPT_EQ"

let opt_trivial_model = env_flag "CN_OPT_TRIVIAL_MODEL"

let opt_lazy_model_solver = env_flag "CN_OPT_LAZY_MODEL_SOLVER"

let opt_dedup = env_flag "CN_OPT_DEDUP"

let opt_conservative_unknown = env_flag ~default:true "CN_OPT_CONSERVATIVE_UNKNOWN"

let stats_file = Sys.getenv_opt "CN_STATS_FILE"

(* ---------------------------------------------------------------------------*)
(* Funnel Stats                                                               *)
(* ---------------------------------------------------------------------------*)

module Stats = struct
  let start_time = Unix.gettimeofday ()

  let provable_calls = ref 0

  let trivially_resolved = ref 0

  let eq_resolved = ref 0

  let trivial_model_hits = ref 0

  let cache_hits = ref 0

  let left_unsat_skips = ref 0

  let smt_calls = ref 0

  let smt_unsat = ref 0

  let smt_sat = ref 0

  let smt_unknown = ref 0

  let smt_time_s = ref 0.0

  let coi_queries = ref 0

  let coi_total_assumptions = ref 0

  let coi_kept_assumptions = ref 0

  let kanon_rewrites = ref 0

  let unrelated_checks = ref 0

  let unrelated_sat = ref 0

  let unrelated_unsat = ref 0

  let unrelated_unknown = ref 0

  let unrelated_skipped_cached = ref 0

  let inc r = r := !r + 1

  let add_smt_time dt = smt_time_s := !smt_time_s +. dt

  let record_coi ~total ~kept =
    incr coi_queries;
    coi_total_assumptions := !coi_total_assumptions + total;
    coi_kept_assumptions := !coi_kept_assumptions + kept


  let dump_to_file path =
    let total_time_s = Unix.gettimeofday () -. start_time in
    let json : Yojson.Safe.t =
      `Assoc
        [ ("provable_calls", `Int !provable_calls);
          ("trivially_resolved", `Int !trivially_resolved);
          ("eq_resolved", `Int !eq_resolved);
          ("trivial_model_hits", `Int !trivial_model_hits);
          ("cache_hits", `Int !cache_hits);
          ("left_unsat_skips", `Int !left_unsat_skips);
          ("smt_calls", `Int !smt_calls);
          ("smt_unsat", `Int !smt_unsat);
          ("smt_sat", `Int !smt_sat);
          ("smt_unknown", `Int !smt_unknown);
          ("smt_time_s", `Float !smt_time_s);
          ("coi_queries", `Int !coi_queries);
          ("coi_total_assumptions", `Int !coi_total_assumptions);
          ("coi_kept_assumptions", `Int !coi_kept_assumptions);
          ("kanon_rewrites", `Int !kanon_rewrites);
          ("unrelated_checks", `Int !unrelated_checks);
          ("unrelated_sat", `Int !unrelated_sat);
          ("unrelated_unsat", `Int !unrelated_unsat);
          ("unrelated_unknown", `Int !unrelated_unknown);
          ("unrelated_skipped_cached", `Int !unrelated_skipped_cached);
          ("total_time_s", `Float total_time_s)
        ]
    in
    try
      let oc = open_out path in
      Yojson.Safe.pretty_to_channel oc json;
      output_char oc '\n';
      close_out oc
    with
    | _ -> ()


  let () =
    match stats_file with
    | Some path when not (String.equal path "") ->
      at_exit (fun () -> dump_to_file path);
      let prev = ref Sys.Signal_default in
      let handle signum =
        dump_to_file path;
        match !prev with
        | Sys.Signal_handle f -> f signum
        | Sys.Signal_default ->
          Sys.set_signal signum Sys.Signal_default;
          Unix.kill (Unix.getpid ()) signum
        | Sys.Signal_ignore -> ()
      in
      prev := Sys.signal Sys.sigterm (Sys.Signal_handle handle)
    | _ -> ()
end

(* ---------------------------------------------------------------------------*)
(* Symbol Extraction for COI Slicing                                          *)
(* ---------------------------------------------------------------------------*)

let default_sentinel_sym = Sym.fresh "__cn_opt_default_sentinel"

let mul_nosmt_sym = Sym.fresh "__cn_opt_mul_nosmt"

let div_nosmt_sym = Sym.fresh "__cn_opt_div_nosmt"

let exp_nosmt_sym = Sym.fresh "__cn_opt_exp_nosmt"

let rem_nosmt_sym = Sym.fresh "__cn_opt_rem_nosmt"

let mod_nosmt_sym = Sym.fresh "__cn_opt_mod_nosmt"

let bw_clz_nosmt_sym = Sym.fresh "__cn_opt_bw_clz_nosmt"

let bw_ctz_nosmt_sym = Sym.fresh "__cn_opt_bw_ctz_nosmt"

let bw_ffs_nosmt_sym = Sym.fresh "__cn_opt_bw_ffs_nosmt"

let bw_fls_nosmt_sym = Sym.fresh "__cn_opt_bw_fls_nosmt"

let compute_uninterp_fns (globals : Global.t) : Sym.Set.t =
  let open Definition.Function in
  let initial =
    Sym.Map.fold
      (fun f def acc ->
         match def.body with
         | Uninterp | Rec_Def _ -> Sym.Set.add f acc
         | Def _ -> acc)
      globals.logical_functions
      Sym.Set.empty
  in
  (* Propagate through Def bodies so a Def calling an Uninterp/Rec_Def is also tracked *)
  let rec fixpoint s =
    let s' =
      Sym.Map.fold
        (fun f def acc ->
           if Sym.Set.mem f acc then
             acc
           else (
             match def.body with
             | Def body ->
               let calls = IT.preds_of body in
               if not (Sym.Set.disjoint calls acc) then Sym.Set.add f acc else acc
             | Uninterp | Rec_Def _ -> Sym.Set.add f acc))
        globals.logical_functions
        s
    in
    if Sym.Set.cardinal s' = Sym.Set.cardinal s then s else fixpoint s'
  in
  fixpoint initial


let term_symbols ~uninterp_fns (it : IT.t) : Sym.Set.t * bool =
  let fvs = IT.free_vars it in
  let preds = Sym.Set.inter (IT.preds_of it) uninterp_fns in
  let extra_syms =
    IT.fold_subterms
      (fun _ acc t ->
         match IT.get_term t with
         | Terms.Const (Terms.Default _) -> Sym.Set.add default_sentinel_sym acc
         | Terms.Binop (Terms.MulNoSMT, _, _) -> Sym.Set.add mul_nosmt_sym acc
         | Terms.Binop (Terms.DivNoSMT, _, _) -> Sym.Set.add div_nosmt_sym acc
         | Terms.Binop (Terms.ExpNoSMT, _, _) -> Sym.Set.add exp_nosmt_sym acc
         | Terms.Binop (Terms.RemNoSMT, _, _) -> Sym.Set.add rem_nosmt_sym acc
         | Terms.Binop (Terms.ModNoSMT, _, _) -> Sym.Set.add mod_nosmt_sym acc
         | Terms.Unop (Terms.BW_CLZ_NoSMT, _) -> Sym.Set.add bw_clz_nosmt_sym acc
         | Terms.Unop (Terms.BW_CTZ_NoSMT, _) -> Sym.Set.add bw_ctz_nosmt_sym acc
         | Terms.Unop (Terms.BW_FFS_NoSMT, _) ->
           Sym.Set.add bw_ffs_nosmt_sym (Sym.Set.add bw_ctz_nosmt_sym acc)
         | Terms.Unop (Terms.BW_FLS_NoSMT, _) ->
           Sym.Set.add bw_fls_nosmt_sym (Sym.Set.add bw_clz_nosmt_sym acc)
         | _ -> acc)
      Sym.Set.empty
      it
  in
  let syms = Sym.Set.union (Sym.Set.union fvs preds) extra_syms in
  (syms, Sym.Set.is_empty syms)


(* ---------------------------------------------------------------------------*)
(* Canonical Serialization & Alpha-Renaming Query Cache Key                   *)
(* ---------------------------------------------------------------------------*)

module KeyBuf = struct
  let add_char = Buffer.add_char

  let add_str = Buffer.add_string

  let add_int b i =
    Buffer.add_string b (string_of_int i);
    Buffer.add_char b ';'


  let rec add_bt b (bt : BT.t) =
    match bt with
    | Unit -> add_str b "U;"
    | Bool -> add_str b "B;"
    | Integer -> add_str b "Z;"
    | MemByte -> add_str b "MB;"
    | Bits (Signed, n) ->
      add_str b "BS";
      add_int b n
    | Bits (Unsigned, n) ->
      add_str b "BU";
      add_int b n
    | Real -> add_str b "R;"
    | Alloc_id -> add_str b "AI;"
    | Loc () -> add_str b "L;"
    | CType -> add_str b "CT;"
    | Struct s ->
      add_str b "ST";
      add_int b (Sym.num s)
    | Datatype s ->
      add_str b "DT";
      add_int b (Sym.num s)
    | Record ms ->
      add_str b "RC(";
      List.iter
        (fun (id, t) ->
           add_str b (Id.get_string id);
           add_char b ':';
           add_bt b t)
        ms;
      add_char b ')'
    | Map (k, v) ->
      add_str b "MP(";
      add_bt b k;
      add_bt b v;
      add_char b ')'
    | List t ->
      add_str b "LS(";
      add_bt b t;
      add_char b ')'
    | Tuple ts ->
      add_str b "TP(";
      List.iter (add_bt b) ts;
      add_char b ')'
    | Set t ->
      add_str b "SE(";
      add_bt b t;
      add_char b ')'
    | Option t ->
      add_str b "OP(";
      add_bt b t;
      add_char b ')'


  let add_sct b (ct : Sctypes.t) =
    add_str b (Pp.plain (Sctypes.pp ct));
    add_char b ';'


  let add_const b (c : Terms.const) =
    match c with
    | Z z ->
      add_str b "z:";
      add_str b (Z.to_string z);
      add_char b ';'
    | Bits ((Signed, n), z) ->
      let z = BT.normalise_to_range (Signed, n) z in
      add_str b "bs:";
      add_int b n;
      add_str b (Z.to_string z);
      add_char b ';'
    | Bits ((Unsigned, n), z) ->
      let z = BT.normalise_to_range (Unsigned, n) z in
      add_str b "bu:";
      add_int b n;
      add_str b (Z.to_string z);
      add_char b ';'
    | Q q ->
      add_str b "q:";
      add_str b (Q.to_string q);
      add_char b ';'
    | MemByte { alloc_id; value } ->
      add_str b "mb:";
      (match alloc_id with
       | None -> add_str b "N:"
       | Some a ->
         add_str b "S:";
         add_str b (Z.to_string a);
         add_char b ':');
      add_str b (Z.to_string value);
      add_char b ';'
    | Pointer { alloc_id; addr } ->
      add_str b "p:";
      add_str b (Z.to_string alloc_id);
      add_char b ':';
      add_str b (Z.to_string addr);
      add_char b ';'
    | Alloc_id z ->
      add_str b "ai:";
      add_str b (Z.to_string z);
      add_char b ';'
    | Bool true -> add_str b "T;"
    | Bool false -> add_str b "F;"
    | Unit -> add_str b "u;"
    | Null -> add_str b "null;"
    | CType_const ct ->
      add_str b "ct:";
      add_sct b ct
    | Default bt ->
      add_str b "def:";
      add_bt b bt


  let add_unop b (op : Terms.unop) =
    add_str
      b
      (match op with
       | Not -> "!"
       | Negate -> "~"
       | BW_CLZ_NoSMT -> "clz"
       | BW_CTZ_NoSMT -> "ctz"
       | BW_FFS_NoSMT -> "ffs"
       | BW_FLS_NoSMT -> "fls"
       | BW_Compl -> "b~"
      )


  let add_binop b (op : Terms.binop) =
    add_str
      b
      (match op with
       | And -> "&&"
       | Or -> "||"
       | Implies -> "=>"
       | Add -> "+"
       | Sub -> "-"
       | Mul -> "*"
       | MulNoSMT -> "*n"
       | Div -> "/"
       | DivNoSMT -> "/n"
       | Exp -> "^"
       | ExpNoSMT -> "^n"
       | Rem -> "%"
       | RemNoSMT -> "%n"
       | Mod -> "mod"
       | ModNoSMT -> "modn"
       | BW_Xor -> "bx"
       | BW_And -> "ba"
       | BW_Or -> "bo"
       | ShiftLeft -> "<<"
       | ShiftRight -> ">>"
       | LT -> "<"
       | LE -> "<="
       | Min -> "min"
       | Max -> "max"
       | EQ -> "=="
       | LTPointer -> "<p"
       | LEPointer -> "<=p"
       | SetUnion -> "su"
       | SetIntersection -> "si"
       | SetDifference -> "sd"
       | SetMember -> "sm"
       | Subset -> "ss")


  type sym_mode =
    | Exact
    | AlphaAssign of (int, int) Hashtbl.t * int ref
    | AlphaProbe of (int, int) Hashtbl.t

  let rec add_pat b binders depth (Terms.Pat (p_, bt, _)) =
    add_bt b bt;
    match p_ with
    | PSym s ->
      add_str b "ps";
      add_int b depth;
      (Sym.Map.add s depth binders, depth + 1)
    | PWild ->
      add_str b "pw;";
      (binders, depth)
    | PConstructor (c, fs) ->
      add_str b "pc";
      add_int b (Sym.num c);
      add_char b '(';
      let binders, depth =
        List.fold_left
          (fun (bs, d) (id, p) ->
             add_str b (Id.get_string id);
             add_char b '=';
             add_pat b bs d p)
          (binders, depth)
          fs
      in
      add_char b ')';
      (binders, depth)


  let rec add_it mode b binders depth (Terms.IT (t_, bt, _)) =
    add_bt b bt;
    match t_ with
    | Const c -> add_const b c
    | Sym s ->
      (match Sym.Map.find_opt s binders with
       | Some idx ->
         add_str b "b";
         add_int b idx
       | None ->
         let n = Sym.num s in
         (match mode with
          | Exact ->
            add_str b "v";
            add_int b n
          | AlphaAssign (tbl, next_id) ->
            let id =
              match Hashtbl.find_opt tbl n with
              | Some id -> id
              | None ->
                let id = !next_id in
                incr next_id;
                Hashtbl.add tbl n id;
                id
            in
            add_str b "a";
            add_int b id
          | AlphaProbe tbl ->
            (match Hashtbl.find_opt tbl n with
             | Some id ->
               add_str b "a";
               add_int b id
             | None -> add_str b "?;")))
    | Unop (op, e) ->
      add_char b '(';
      add_unop b op;
      add_char b ' ';
      add_it mode b binders depth e;
      add_char b ')'
    | Binop (op, e1, e2) ->
      add_char b '(';
      add_binop b op;
      add_char b ' ';
      add_it mode b binders depth e1;
      add_it mode b binders depth e2;
      add_char b ')'
    | ITE (c, t1, t2) ->
      add_str b "(ite ";
      add_it mode b binders depth c;
      add_it mode b binders depth t1;
      add_it mode b binders depth t2;
      add_char b ')'
    | EachI ((i1, (s, sbt), i2), body) ->
      add_str b "(ei ";
      add_int b i1;
      add_int b i2;
      add_bt b sbt;
      add_it mode b (Sym.Map.add s depth binders) (depth + 1) body;
      add_char b ')'
    | Tuple es ->
      add_str b "(tup ";
      List.iter (add_it mode b binders depth) es;
      add_char b ')'
    | NthTuple (n, e) ->
      add_str b "(nt ";
      add_int b n;
      add_it mode b binders depth e;
      add_char b ')'
    | Struct (tag, fs) ->
      add_str b "(st ";
      add_int b (Sym.num tag);
      List.iter
        (fun (id, e) ->
           add_str b (Id.get_string id);
           add_char b '=';
           add_it mode b binders depth e)
        fs;
      add_char b ')'
    | StructMember (e, id) ->
      add_str b "(sm ";
      add_str b (Id.get_string id);
      add_char b ' ';
      add_it mode b binders depth e;
      add_char b ')'
    | StructUpdate ((e1, id), e2) ->
      add_str b "(su ";
      add_str b (Id.get_string id);
      add_char b ' ';
      add_it mode b binders depth e1;
      add_it mode b binders depth e2;
      add_char b ')'
    | Record fs ->
      add_str b "(rc ";
      List.iter
        (fun (id, e) ->
           add_str b (Id.get_string id);
           add_char b '=';
           add_it mode b binders depth e)
        fs;
      add_char b ')'
    | RecordMember (e, id) ->
      add_str b "(rm ";
      add_str b (Id.get_string id);
      add_char b ' ';
      add_it mode b binders depth e;
      add_char b ')'
    | RecordUpdate ((e1, id), e2) ->
      add_str b "(ru ";
      add_str b (Id.get_string id);
      add_char b ' ';
      add_it mode b binders depth e1;
      add_it mode b binders depth e2;
      add_char b ')'
    | Constructor (c, fs) ->
      add_str b "(co ";
      add_int b (Sym.num c);
      List.iter
        (fun (id, e) ->
           add_str b (Id.get_string id);
           add_char b '=';
           add_it mode b binders depth e)
        fs;
      add_char b ')'
    | MemberShift (e, tag, id) ->
      add_str b "(ms ";
      add_int b (Sym.num tag);
      add_str b (Id.get_string id);
      add_char b ' ';
      add_it mode b binders depth e;
      add_char b ')'
    | ArrayShift { base; ct; index } ->
      add_str b "(as ";
      add_sct b ct;
      add_it mode b binders depth base;
      add_it mode b binders depth index;
      add_char b ')'
    | CopyAllocId { addr; loc } ->
      add_str b "(cai ";
      add_it mode b binders depth addr;
      add_it mode b binders depth loc;
      add_char b ')'
    | HasAllocId e ->
      add_str b "(hai ";
      add_it mode b binders depth e;
      add_char b ')'
    | SizeOf ct ->
      add_str b "(sz ";
      add_sct b ct;
      add_char b ')'
    | OffsetOf (tag, id) ->
      add_str b "(oo ";
      add_int b (Sym.num tag);
      add_str b (Id.get_string id);
      add_char b ')'
    | Nil bt' ->
      add_str b "(nil ";
      add_bt b bt';
      add_char b ')'
    | Cons (e1, e2) ->
      add_str b "(cons ";
      add_it mode b binders depth e1;
      add_it mode b binders depth e2;
      add_char b ')'
    | Head e ->
      add_str b "(hd ";
      add_it mode b binders depth e;
      add_char b ')'
    | Tail e ->
      add_str b "(tl ";
      add_it mode b binders depth e;
      add_char b ')'
    | Representable (ct, e) ->
      add_str b "(rep ";
      add_sct b ct;
      add_it mode b binders depth e;
      add_char b ')'
    | Good (ct, e) ->
      add_str b "(gd ";
      add_sct b ct;
      add_it mode b binders depth e;
      add_char b ')'
    | Aligned { t; align } ->
      add_str b "(al ";
      add_it mode b binders depth t;
      add_it mode b binders depth align;
      add_char b ')'
    | WrapI (ity, e) ->
      add_str b "(wi ";
      add_sct b (Sctypes.Integer ity);
      add_it mode b binders depth e;
      add_char b ')'
    | MapConst (kbt, e) ->
      add_str b "(mc ";
      add_bt b kbt;
      add_it mode b binders depth e;
      add_char b ')'
    | MapSet (m, k, v) ->
      add_str b "(mset ";
      add_it mode b binders depth m;
      add_it mode b binders depth k;
      add_it mode b binders depth v;
      add_char b ')'
    | MapGet (m, k) ->
      add_str b "(mget ";
      add_it mode b binders depth m;
      add_it mode b binders depth k;
      add_char b ')'
    | MapDef ((s, sbt), body) ->
      add_str b "(md ";
      add_bt b sbt;
      add_it mode b (Sym.Map.add s depth binders) (depth + 1) body;
      add_char b ')'
    | Apply (fn, args) ->
      add_str b "(ap ";
      add_int b (Sym.num fn);
      List.iter (add_it mode b binders depth) args;
      add_char b ')'
    | Let ((s, e1), e2) ->
      add_str b "(let ";
      add_it mode b binders depth e1;
      add_it mode b (Sym.Map.add s depth binders) (depth + 1) e2;
      add_char b ')'
    | Match (e, cases) ->
      add_str b "(mat ";
      add_it mode b binders depth e;
      List.iter
        (fun (pat, rhs) ->
           let binders', depth' = add_pat b binders depth pat in
           add_it mode b binders' depth' rhs)
        cases;
      add_char b ')'
    | Cast (cbt, e) ->
      add_str b "(cast ";
      add_bt b cbt;
      add_it mode b binders depth e;
      add_char b ')'
    | CN_None bt' ->
      add_str b "(none ";
      add_bt b bt';
      add_char b ')'
    | CN_Some e ->
      add_str b "(some ";
      add_it mode b binders depth e;
      add_char b ')'
    | IsSome e ->
      add_str b "(iss ";
      add_it mode b binders depth e;
      add_char b ')'
    | GetOpt e ->
      add_str b "(go ";
      add_it mode b binders depth e;
      add_char b ')'


  let make_query_key ~alpha (assumptions : IT.t list) (goal : IT.t) (extra : IT.t list) =
    if not alpha then (
      let serialize_one t =
        let b = Buffer.create 64 in
        add_it Exact b Sym.Map.empty 0 t;
        Buffer.contents b
      in
      let goal_s = serialize_one goal in
      let all_assums =
        List.rev_append extra assumptions
        |> List.map serialize_one
        |> List.sort_uniq String.compare
      in
      let b = Buffer.create 256 in
      Buffer.add_string b "G:";
      Buffer.add_string b goal_s;
      Buffer.add_string b "|A:";
      List.iter
        (fun s ->
           Buffer.add_string b s;
           Buffer.add_char b '\n')
        all_assums;
      Buffer.contents b)
    else (
      (* Alpha-renaming canonical key:
         1. Traverse goal first, assigning canonical IDs 0, 1, ... to free symbols.
         2. Probe all assumptions against those IDs, sort assumptions by probe string
            so relative ordering is independent of original Sym.num.
         3. Serialize sorted assumptions with AlphaAssign (deterministic bijection). *)
      let tbl = Hashtbl.create 32 in
      let next_id = ref 0 in
      let mode_assign = AlphaAssign (tbl, next_id) in
      let b = Buffer.create 256 in
      Buffer.add_string b "G:";
      add_it mode_assign b Sym.Map.empty 0 goal;
      let all_assums = List.rev_append extra assumptions in
      let probed =
        List.map
          (fun t ->
             let pb = Buffer.create 64 in
             add_it (AlphaProbe tbl) pb Sym.Map.empty 0 t;
             (Buffer.contents pb, t))
          all_assums
      in
      let sorted = List.sort (fun (s1, _) (s2, _) -> String.compare s1 s2) probed in
      Buffer.add_string b "|A:";
      let prev = ref "" in
      List.iter
        (fun (_, t) ->
           let ab = Buffer.create 64 in
           add_it mode_assign ab Sym.Map.empty 0 t;
           let s = Buffer.contents ab in
           if not (String.equal s !prev) then (
             prev := s;
             Buffer.add_string b s;
             Buffer.add_char b '\n'))
        sorted;
      Buffer.contents b)
end

(* ---------------------------------------------------------------------------*)
(* Equality Union-Find + Simple Interval Pre-Solver (CN_OPT_EQ)               *)
(* ---------------------------------------------------------------------------*)

module EqCtx = struct
  type interval =
    { lo : Z.t option;
      hi : Z.t option
    }

  type t =
    { mutable unsat : bool;
      mutable truths : ITSet.t;
      mutable falsities : ITSet.t;
      mutable parent : IT.t ITMap.t;
      mutable neqs : (IT.t * IT.t) list;
      mutable bounds : interval ITMap.t;
      mutable defs : IT.t Sym.Map.t
    }

  let is_distinct_const (it : IT.t) =
    match IT.get_term it with
    | Const (Z _ | Bits _ | Q _ | Bool _ | Null | Pointer _ | CType_const _) -> true
    | Const (Alloc_id _) -> !IT.use_vip
    | _ -> false


  let distinct_const_equal (a : IT.t) (b : IT.t) =
    match (IT.get_term a, IT.get_term b) with
    | Const (Z z1), Const (Z z2) -> Z.equal z1 z2
    | Const (Bits (i1, z1)), Const (Bits (i2, z2)) ->
      Z.equal (BT.normalise_to_range i1 z1) (BT.normalise_to_range i2 z2)
    | Const (Q q1), Const (Q q2) -> Q.equal q1 q2
    | Const (Bool b1), Const (Bool b2) -> Bool.equal b1 b2
    | Const Null, Const Null -> true
    | Const (Pointer p1), Const (Pointer p2) ->
      Z.equal p1.addr p2.addr && ((not !IT.use_vip) || Z.equal p1.alloc_id p2.alloc_id)
    | Const Null, Const (Pointer _) | Const (Pointer _), Const Null -> false
    | Const (Alloc_id z1), Const (Alloc_id z2) ->
      (not !IT.use_vip) || Z.equal z1 z2
    | Const (CType_const c1), Const (CType_const c2) -> Sctypes.equal c1 c2
    | _ -> IT.equal a b


  let term_rank (it : IT.t) =
    match IT.get_term it with
    | Const _ when is_distinct_const it -> 0
    | Const _ -> 1
    | Sym _ -> 2
    | _ -> 3


  let rec find ctx x =
    match ITMap.find_opt x ctx.parent with
    | None -> x
    | Some p when IT.equal p x -> x
    | Some p ->
      let r = find ctx p in
      ctx.parent <- ITMap.add x r ctx.parent;
      r


  let union ctx a b =
    let ra = find ctx a in
    let rb = find ctx b in
    if not (IT.equal ra rb) then (
      if is_distinct_const ra && is_distinct_const rb && not (distinct_const_equal ra rb)
      then ctx.unsat <- true;
      let ka = term_rank ra in
      let kb = term_rank rb in
      let rep, child =
        if ka < kb || (ka = kb && IT.compare ra rb <= 0) then (ra, rb) else (rb, ra)
      in
      ctx.parent <- ITMap.add child rep ctx.parent;
      (* Propagate linear defs onto rep *)
      (match (IT.get_term child, IT.get_term rep) with
       | Sym sc, Sym sr ->
         if (not (Sym.Map.mem sr ctx.defs)) && Sym.Map.mem sc ctx.defs then
           ctx.defs <- Sym.Map.add sr (Sym.Map.find sc ctx.defs) ctx.defs
       | _ -> ());
      (* Merge intervals onto rep *)
      let merge_opt cmp o1 o2 =
        match (o1, o2) with
        | None, o | o, None -> o
        | Some x, Some y -> Some (cmp x y)
      in
      match (ITMap.find_opt child ctx.bounds, ITMap.find_opt rep ctx.bounds) with
      | Some iv1, Some iv2 ->
        let lo = merge_opt Z.max iv1.lo iv2.lo in
        let hi = merge_opt Z.min iv1.hi iv2.hi in
        (match (lo, hi) with
         | Some l, Some h when Z.gt l h -> ctx.unsat <- true
         | _ -> ());
        ctx.bounds <- ITMap.add rep { lo; hi } ctx.bounds
      | Some iv1, None -> ctx.bounds <- ITMap.add rep iv1 ctx.bounds
      | None, _ -> ())


  let get_num_norm (it : IT.t) =
    match IT.get_term it with
    | Const (Z z) -> Some z
    | Const (Bits (info, z)) -> Some (BT.normalise_to_range info z)
    | _ -> None


  let bt_default_bounds bt =
    match bt with
    | BT.Bits (sign, sz) ->
      let lo, hi = BT.bits_range (sign, sz) in
      { lo = Some lo; hi = Some hi }
    | _ -> { lo = None; hi = None }


  let update_bound ctx x ?lo ?hi () =
    let rx = find ctx x in
    let cur =
      match ITMap.find_opt rx ctx.bounds with
      | Some iv -> iv
      | None -> bt_default_bounds (IT.get_bt rx)
    in
    let new_lo =
      match (cur.lo, lo) with
      | None, o | o, None -> o
      | Some a, Some b -> Some (Z.max a b)
    in
    let new_hi =
      match (cur.hi, hi) with
      | None, o | o, None -> o
      | Some a, Some b -> Some (Z.min a b)
    in
    (match (new_lo, new_hi) with
     | Some l, Some h when Z.gt l h -> ctx.unsat <- true
     | _ -> ());
    ctx.bounds <- ITMap.add rx { lo = new_lo; hi = new_hi } ctx.bounds


  let rec add_fact ctx (it : IT.t) =
    if ctx.unsat then
      ()
    else (
      match IT.get_term it with
      | Const (Bool true) -> ()
      | Const (Bool false) -> ctx.unsat <- true
      | Binop (And, a, b) ->
        add_fact ctx a;
        add_fact ctx b
      | Unop (Not, p) ->
        if ITSet.mem p ctx.truths then ctx.unsat <- true;
        ctx.falsities <- ITSet.add p ctx.falsities;
        (match IT.get_term p with
         | Const (Bool true) -> ctx.unsat <- true
         | Binop (EQ, a, b) -> ctx.neqs <- (a, b) :: ctx.neqs
         | Binop (LT, a, b) ->
           (* not (a < b)  <=>  b <= a *)
           (match (get_num_norm a, get_num_norm b) with
            | Some za, None -> update_bound ctx b ~hi:za ()
            | None, Some zb -> update_bound ctx a ~lo:zb ()
            | Some za, Some zb -> if Z.lt za zb then ctx.unsat <- true
            | None, None -> ())
         | Binop (LE, a, b) ->
           (* not (a <= b)  <=>  b < a *)
           ctx.neqs <- (a, b) :: ctx.neqs;
           (match (get_num_norm a, get_num_norm b) with
            | Some za, None -> update_bound ctx b ~hi:(Z.pred za) ()
            | None, Some zb -> update_bound ctx a ~lo:(Z.succ zb) ()
            | Some za, Some zb -> if Z.leq za zb then ctx.unsat <- true
            | None, None -> ())
         | _ -> ())
      | _ ->
        if ITSet.mem it ctx.falsities then ctx.unsat <- true;
        ctx.truths <- ITSet.add it ctx.truths;
        (match IT.get_term it with
         | Binop (EQ, a, b) ->
           union ctx a b;
           let record_def lhs rhs =
             match (IT.get_term (find ctx lhs), IT.get_term rhs) with
             | Sym s, Binop ((Add | Sub), _, _) ->
               if (not (Sym.Map.mem s ctx.defs)) && not (Sym.Set.mem s (IT.free_vars rhs))
               then ctx.defs <- Sym.Map.add s rhs ctx.defs
             | _ -> ()
           in
           record_def a b;
           record_def b a;
           (match (get_num_norm a, get_num_norm b) with
            | Some za, None -> update_bound ctx b ~lo:za ~hi:za ()
            | None, Some zb -> update_bound ctx a ~lo:zb ~hi:zb ()
            | _ -> ())
         | Binop (LE, a, b) ->
           (match (get_num_norm a, get_num_norm b) with
            | Some za, None -> update_bound ctx b ~lo:za ()
            | None, Some zb -> update_bound ctx a ~hi:zb ()
            | Some za, Some zb -> if Z.gt za zb then ctx.unsat <- true
            | None, None -> ())
         | Binop (LT, a, b) ->
           ctx.neqs <- (a, b) :: ctx.neqs;
           (match (get_num_norm a, get_num_norm b) with
            | Some za, None -> update_bound ctx b ~lo:(Z.succ za) ()
            | None, Some zb -> update_bound ctx a ~hi:(Z.pred zb) ()
            | Some za, Some zb -> if Z.geq za zb then ctx.unsat <- true
            | None, None -> ())
         | _ -> ()))


  let build (assumptions : IT.t list) : t =
    let ctx =
      { unsat = false;
        truths = ITSet.empty;
        falsities = ITSet.empty;
        parent = ITMap.empty;
        neqs = [];
        bounds = ITMap.empty;
        defs = Sym.Map.empty
      }
    in
    List.iter (add_fact ctx) assumptions;
    if not ctx.unsat then
      List.iter
        (fun (a, b) -> if IT.equal (find ctx a) (find ctx b) then ctx.unsat <- true)
        ctx.neqs;
    (* Also check constant representatives against interval bounds *)
    if not ctx.unsat then
      ITMap.iter
        (fun k iv ->
           let rk = find ctx k in
           match get_num_norm rk with
           | Some z ->
             (match iv.lo with Some l when Z.lt z l -> ctx.unsat <- true | _ -> ());
             (match iv.hi with Some h when Z.gt z h -> ctx.unsat <- true | _ -> ())
           | None -> ())
        ctx.bounds;
    ctx


  let get_interval ctx x =
    let rx = find ctx x in
    match get_num_norm rx with
    | Some z -> { lo = Some z; hi = Some z }
    | None ->
      (match ITMap.find_opt rx ctx.bounds with
       | Some iv -> iv
       | None -> bt_default_bounds (IT.get_bt rx))


  let prove_le ctx a b =
    if IT.equal (find ctx a) (find ctx b) then
      true
    else (
      let iva = get_interval ctx a in
      let ivb = get_interval ctx b in
      match (iva.hi, ivb.lo) with
      | Some ha, Some lb -> Z.leq ha lb
      | _ -> false)


  let prove_lt ctx a b =
    let iva = get_interval ctx a in
    let ivb = get_interval ctx b in
    match (iva.hi, ivb.lo) with
    | Some ha, Some lb -> Z.lt ha lb
    | _ -> false


  let are_neq ctx a b =
    let ra = find ctx a in
    let rb = find ctx b in
    if is_distinct_const ra && is_distinct_const rb && not (distinct_const_equal ra rb)
    then true
    else if prove_lt ctx a b || prove_lt ctx b a then
      true
    else
      List.exists
        (fun (x, y) ->
           let rx = find ctx x in
           let ry = find ctx y in
           (IT.equal rx ra && IT.equal ry rb) || (IT.equal rx rb && IT.equal ry ra))
        ctx.neqs


  (* Substitute terms via union-find rep AND acyclic linear defs (Sym -> Add/Sub) *)
  let rewrite_with_uf ctx (it : IT.t) : IT.t =
    let rec rw visited depth (Terms.IT (t_, bt, loc) as orig) =
      if depth > 48 then
        orig
      else (
        let d = depth + 1 in
        let expand_sym s fallback =
          if (not (Sym.Set.mem s visited)) && Sym.Map.mem s ctx.defs then (
            let (Terms.IT (dt_, dbt, dloc)) = Sym.Map.find s ctx.defs in
            let v' = Sym.Set.add s visited in
            match dt_ with
            | Binop (op, e1, e2) ->
              Terms.IT (Binop (op, rw v' d e1, rw v' d e2), dbt, dloc)
            | _ -> rw v' d (Terms.IT (dt_, dbt, dloc)))
          else
            fallback
        in
        match t_ with
        | Sym s ->
          let r = find ctx orig in
          if not (IT.equal r orig) && term_rank r <= 2 then (
            match IT.get_term r with
            | Sym sr -> expand_sym sr r
            | _ -> r)
          else
            expand_sym s orig
        | _ ->
          let r = find ctx orig in
          if not (IT.equal r orig) && term_rank r = 0 then
            r
          else (
            match t_ with
            | Unop (op, e) -> IT (Unop (op, rw visited d e), bt, loc)
            | Binop (op, e1, e2) ->
              IT (Binop (op, rw visited d e1, rw visited d e2), bt, loc)
            | ITE (c, t1, t2) ->
              IT (ITE (rw visited d c, rw visited d t1, rw visited d t2), bt, loc)
            | Cast (cbt, e) -> IT (Cast (cbt, rw visited d e), bt, loc)
            | WrapI (ity, e) -> IT (WrapI (ity, rw visited d e), bt, loc)
            | StructMember (e, id) -> IT (StructMember (rw visited d e, id), bt, loc)
            | RecordMember (e, id) -> IT (RecordMember (rw visited d e, id), bt, loc)
            | NthTuple (n, e) -> IT (NthTuple (n, rw visited d e), bt, loc)
            | HasAllocId e -> IT (HasAllocId (rw visited d e), bt, loc)
            | ArrayShift { base; ct; index } ->
              IT
                ( ArrayShift
                    { base = rw visited d base; ct; index = rw visited d index },
                  bt,
                  loc )
            | MemberShift (e, tag, id) ->
              IT (MemberShift (rw visited d e, tag, id), bt, loc)
            | _ -> orig))
    in
    rw Sym.Set.empty 0 it


  let try_prove ~(simp_it : IT.t -> IT.t) ctx (goal : IT.t) : bool =
    if ctx.unsat then
      true
    else (
      let rec check depth g =
        if depth > 16 then
          false
        else (
          match IT.get_term g with
          | Const (Bool true) -> true
          | _ when ITSet.mem g ctx.truths -> true
          | Binop (And, a, b) -> check (depth + 1) a && check (depth + 1) b
          | Binop (Or, a, b) -> check (depth + 1) a || check (depth + 1) b
          | Binop (Implies, a, b) ->
            check (depth + 1) b
            || ITSet.mem a ctx.falsities
            || check (depth + 1) (IT.not_ a (IT.get_loc a))
          | Binop (EQ, a, b) -> IT.equal (find ctx a) (find ctx b)
          | Binop (LE, a, b) -> prove_le ctx a b
          | Binop (LT, a, b) -> prove_lt ctx a b
          | Unop (Not, p) ->
            ITSet.mem p ctx.falsities
            ||
            (match IT.get_term p with
             | Const (Bool false) -> true
             | Binop (EQ, a, b) -> are_neq ctx a b
             | Binop (LT, a, b) -> prove_le ctx b a
             | Binop (LE, a, b) -> prove_lt ctx b a
             | _ -> false)
          | _ -> false)
      in
      if check 0 goal then
        true
      else (
        let rewritten = simp_it (rewrite_with_uf ctx goal) in
        if IT.equal rewritten goal then
          false
        else
          check 0 rewritten))
end

(* ---------------------------------------------------------------------------*)
(* Trivial-Model Concrete Witness Pre-Check (CN-S8, CN_OPT_TRIVIAL_MODEL)     *)
(* ---------------------------------------------------------------------------*)

module TrivialModel = struct
  type mval =
    | VConst of Terms.const
    | VRecord of (Id.t * mval) list
    | VTuple of mval list
    | VMap of (Terms.const * mval) list * mval

  let bv_mask sz = Z.pred (Z.shift_left Z.one sz)

  let bv_to_u sz z = Z.logand z (bv_mask sz)

  let eval_const_eq c1 c2 =
    match (c1, c2) with
    | Terms.Z z1, Terms.Z z2 -> Some (Z.equal z1 z2)
    | Bits (i1, z1), Bits (i2, z2) ->
      Some (Z.equal (BT.normalise_to_range i1 z1) (BT.normalise_to_range i2 z2))
    | Bool b1, Bool b2 -> Some (Bool.equal b1 b2)
    | Null, Null -> Some true
    | Null, Pointer _ | Pointer _, Null -> Some false
    | Pointer p1, Pointer p2 ->
      Some (Z.equal p1.addr p2.addr && ((not !IT.use_vip) || Z.equal p1.alloc_id p2.alloc_id))
    | Alloc_id z1, Alloc_id z2 -> Some ((not !IT.use_vip) || Z.equal z1 z2)
    | Unit, Unit -> Some true
    | CType_const a, CType_const b -> Some (Sctypes.equal a b)
    | _ -> None


  let rec eval_mval_eq v1 v2 =
    match (v1, v2) with
    | VConst c1, VConst c2 -> eval_const_eq c1 c2
    | VRecord f1, VRecord f2 when List.length f1 = List.length f2 ->
      let rec loop xs ys =
        match (xs, ys) with
        | [], [] -> Some true
        | (id1, a) :: xs', (id2, b) :: ys' when Id.equal id1 id2 ->
          (match eval_mval_eq a b with
           | Some true -> loop xs' ys'
           | Some false -> Some false
           | None -> None)
        | _ -> None
      in
      loop f1 f2
    | VTuple t1, VTuple t2 when List.length t1 = List.length t2 ->
      let rec loop xs ys =
        match (xs, ys) with
        | [], [] -> Some true
        | a :: xs', b :: ys' ->
          (match eval_mval_eq a b with
           | Some true -> loop xs' ys'
           | Some false -> Some false
           | None -> None)
        | _ -> None
      in
      loop t1 t2
    | _ -> None


  let rec eval ~(globals : Global.t) ~depth (env : mval Sym.Map.t) (Terms.IT (t_, bt, loc))
    : mval option
    =
    if depth > 64 then
      None
    else (
      let ev = eval ~globals ~depth:(depth + 1) env in
      let ev_c e = match ev e with Some (VConst c) -> Some c | _ -> None in
      let ret_c c = Some (VConst c) in
      match t_ with
      | Const (Default _) -> None
      | Const c -> ret_c c
      | Sym s -> Sym.Map.find_opt s env
      | SizeOf ct -> ev (IT.int_lit_ (Memory.size_of_ctype ct) bt loc)
      | OffsetOf (tag, member) ->
        (match Sym.Map.find_opt tag globals.struct_decls with
         | Some decl ->
           (match Memory.member_offset decl member with
            | Some off -> ev (IT.int_lit_ off bt loc)
            | None -> None)
         | None -> None)
      | Good (ct, e) -> ev (IT.good_value globals.struct_decls ct e loc)
      | Representable (ct, e) -> ev (IT.representable globals.struct_decls ct e loc)
      | Record fs ->
        let rec loop acc = function
          | [] -> Some (VRecord (List.rev acc))
          | (id, e) :: rest ->
            (match ev e with Some v -> loop ((id, v) :: acc) rest | None -> None)
        in
        loop [] fs
      | RecordMember (e, id) ->
        (match ev e with
         | Some (VRecord fs) -> List.assoc_opt Id.equal id fs
         | _ -> None)
      | Tuple es ->
        let rec loop acc = function
          | [] -> Some (VTuple (List.rev acc))
          | e :: rest ->
            (match ev e with Some v -> loop (v :: acc) rest | None -> None)
        in
        loop [] es
      | NthTuple (n, e) ->
        (match ev e with
         | Some (VTuple vs) -> List.nth_opt vs n
         | _ -> None)
      | MapConst (_, e) -> Option.map (fun v -> VMap ([], v)) (ev e)
      | MapSet (m, k, v) ->
        (match (ev m, ev_c k, ev v) with
         | Some (VMap (entries, def)), Some kc, Some vv ->
           Some (VMap ((kc, vv) :: entries, def))
         | _ -> None)
      | MapGet (m, k) ->
        (match (ev m, ev_c k) with
         | Some (VMap (entries, def)), Some kc ->
           let rec lookup = function
             | [] -> Some def
             | (ek, evv) :: rest ->
               (match eval_const_eq ek kc with
                | Some true -> Some evv
                | Some false -> lookup rest
                | None -> None)
           in
           lookup entries
         | _ -> None)
      | Apply (fn, args) ->
        (match Sym.Map.find_opt fn globals.logical_functions with
         | Some { Definition.Function.body = Def body; args = params; _ }
           when List.length args = List.length params ->
           let rec bind acc ps es =
             match (ps, es) with
             | [], [] -> Some acc
             | (s, _) :: ps', e :: es' ->
               (match ev e with
                | Some v -> bind (Sym.Map.add s v acc) ps' es'
                | None -> None)
             | _ -> None
           in
           (match bind Sym.Map.empty params args with
            | Some env' -> eval ~globals ~depth:(depth + 1) env' body
            | None -> None)
         | _ -> None)
      | ArrayShift { base; ct; index } ->
        (match (ev_c base, ev_c index) with
         | Some (Pointer p), Some (Bits ((s, sz), idx)) ->
           let idx_z = BT.normalise_to_range (s, sz) idx in
           let sz_z = Z.of_int (Memory.size_of_ctype ct) in
           let addr = bv_to_u 64 (Z.add p.addr (Z.mul sz_z idx_z)) in
           ret_c (Pointer { p with addr })
         | _ -> None)
      | MemberShift (base, tag, member) ->
        (match (ev_c base, Sym.Map.find_opt tag globals.struct_decls) with
         | Some (Pointer p), Some decl ->
           (match Memory.member_offset decl member with
            | Some off ->
              let addr = bv_to_u 64 (Z.add p.addr (Z.of_int off)) in
              ret_c (Pointer { p with addr })
            | None -> None)
         | _ -> None)
      | HasAllocId e ->
        (match ev_c e with
         | Some (Pointer _) -> ret_c (Bool true)
         | Some Null -> ret_c (Bool false)
         | _ -> None)
      | Cast (cbt, e) ->
        (match (ev_c e, cbt) with
         | Some (Pointer p), BT.Bits (sign, sz) ->
           ret_c (Bits ((sign, sz), BT.normalise_to_range (sign, sz) p.addr))
         | Some Null, BT.Bits (sign, sz) -> ret_c (Bits ((sign, sz), Z.zero))
         | Some (Pointer p), BT.Alloc_id -> ret_c (Alloc_id p.alloc_id)
         | Some (Bits (i2, z)), BT.Bits (sign, sz) ->
           let z' = BT.normalise_to_range (sign, sz) (BT.normalise_to_range i2 z) in
           ret_c (Bits ((sign, sz), z'))
         | Some (Bits (i2, z)), BT.Loc () ->
           let addr = BT.normalise_to_range (Unsigned, 64) (BT.normalise_to_range i2 z) in
           if Z.equal addr Z.zero then ret_c Null else None
         | _ -> None)
      | Aligned { t; align } ->
        (match (ev_c t, ev_c align) with
         | Some (Pointer p), Some (Bits ((Unsigned, sz), a)) ->
           let ua = bv_to_u sz a in
           if Z.gt ua Z.zero then
             ret_c (Bool (Z.equal (Z.rem (bv_to_u sz p.addr) ua) Z.zero))
           else
             None
         | Some Null, Some (Bits ((Unsigned, sz), a)) ->
           let ua = bv_to_u sz a in
           if Z.gt ua Z.zero then ret_c (Bool true) else None
         | _ -> None)
      | Unop (op, e) ->
        (match (op, ev_c e, bt) with
         | Not, Some (Bool b), _ -> ret_c (Bool (not b))
         | Negate, Some (Z z), _ -> ret_c (Z (Z.neg z))
         | Negate, Some (Bits ((s, sz), z)), _ ->
           ret_c (Bits ((s, sz), BT.normalise_to_range (s, sz) (Z.neg z)))
         | BW_Compl, Some (Bits ((s, sz), z)), _ ->
           let u = bv_to_u sz z in
           ret_c (Bits ((s, sz), BT.normalise_to_range (s, sz) (Z.logxor u (bv_mask sz))))
         | _ -> None)
      | ITE (c, t1, t2) ->
        (match ev_c c with
         | Some (Bool true) -> ev t1
         | Some (Bool false) -> ev t2
         | _ -> None)
      | Binop (And, e1, e2) ->
        (match ev_c e1 with
         | Some (Bool false) -> ret_c (Bool false)
         | Some (Bool true) -> ev e2
         | _ ->
           (match ev_c e2 with
            | Some (Bool false) -> ret_c (Bool false)
            | _ -> None))
      | Binop (Or, e1, e2) ->
        (match ev_c e1 with
         | Some (Bool true) -> ret_c (Bool true)
         | Some (Bool false) -> ev e2
         | _ ->
           (match ev_c e2 with
            | Some (Bool true) -> ret_c (Bool true)
            | _ -> None))
      | Binop (Implies, e1, e2) ->
        (match ev_c e1 with
         | Some (Bool false) -> ret_c (Bool true)
         | Some (Bool true) -> ev e2
         | _ ->
           (match ev_c e2 with
            | Some (Bool true) -> ret_c (Bool true)
            | _ -> None))
      | Binop (EQ, e1, e2) ->
        (match (ev e1, ev e2) with
         | Some v1, Some v2 ->
           Option.map (fun b -> VConst (Terms.Bool b)) (eval_mval_eq v1 v2)
         | _ -> None)
      | Binop (op, e1, e2) ->
        (match (op, ev_c e1, ev_c e2) with
         | Add, Some (Z z1), Some (Z z2) -> ret_c (Z (Z.add z1 z2))
         | Sub, Some (Z z1), Some (Z z2) -> ret_c (Z (Z.sub z1 z2))
         | Mul, Some (Z z1), Some (Z z2) -> ret_c (Z (Z.mul z1 z2))
         | LT, Some (Z z1), Some (Z z2) -> ret_c (Bool (Z.lt z1 z2))
         | LE, Some (Z z1), Some (Z z2) -> ret_c (Bool (Z.leq z1 z2))
         | Add, Some (Bits ((s, sz), z1)), Some (Bits (_, z2)) ->
           ret_c (Bits ((s, sz), BT.normalise_to_range (s, sz) (Z.add z1 z2)))
         | Sub, Some (Bits ((s, sz), z1)), Some (Bits (_, z2)) ->
           ret_c (Bits ((s, sz), BT.normalise_to_range (s, sz) (Z.sub z1 z2)))
         | Mul, Some (Bits ((s, sz), z1)), Some (Bits (_, z2)) ->
           ret_c (Bits ((s, sz), BT.normalise_to_range (s, sz) (Z.mul z1 z2)))
         | BW_And, Some (Bits ((s, sz), z1)), Some (Bits (_, z2)) ->
           let u = Z.logand (bv_to_u sz z1) (bv_to_u sz z2) in
           ret_c (Bits ((s, sz), BT.normalise_to_range (s, sz) u))
         | BW_Or, Some (Bits ((s, sz), z1)), Some (Bits (_, z2)) ->
           let u = Z.logor (bv_to_u sz z1) (bv_to_u sz z2) in
           ret_c (Bits ((s, sz), BT.normalise_to_range (s, sz) u))
         | BW_Xor, Some (Bits ((s, sz), z1)), Some (Bits (_, z2)) ->
           let u = Z.logxor (bv_to_u sz z1) (bv_to_u sz z2) in
           ret_c (Bits ((s, sz), BT.normalise_to_range (s, sz) u))
         | Mod, Some (Bits ((Unsigned, sz), z1)), Some (Bits (_, z2)) ->
           let u2 = bv_to_u sz z2 in
           if Z.gt u2 Z.zero then
             ret_c (Bits ((Unsigned, sz), Z.rem (bv_to_u sz z1) u2))
           else
             None
         | LT, Some (Bits ((s, sz), z1)), Some (Bits (_, z2)) ->
           let a = BT.normalise_to_range (s, sz) z1 in
           let b = BT.normalise_to_range (s, sz) z2 in
           ret_c (Bool (Z.lt a b))
         | LE, Some (Bits ((s, sz), z1)), Some (Bits (_, z2)) ->
           let a = BT.normalise_to_range (s, sz) z1 in
           let b = BT.normalise_to_range (s, sz) z2 in
           ret_c (Bool (Z.leq a b))
         | LTPointer, Some (Pointer p1), Some (Pointer p2) ->
           ret_c (Bool (Z.lt (bv_to_u 64 p1.addr) (bv_to_u 64 p2.addr)))
         | LEPointer, Some (Pointer p1), Some (Pointer p2) ->
           ret_c (Bool (Z.leq (bv_to_u 64 p1.addr) (bv_to_u 64 p2.addr)))
         | _ -> None)
      | _ -> None)


  let seed_from_assertions (its : IT.t list) : mval Sym.Map.t =
    let rec harvest env it =
      match IT.get_term it with
      | Binop (And, a, b) -> harvest (harvest env a) b
      | Binop (EQ, a, b) ->
        (match (IT.get_term a, IT.get_term b) with
         | Sym s, Const c when not (match c with Default _ -> true | _ -> false) ->
           if Sym.Map.mem s env then env else Sym.Map.add s (VConst c) env
         | Const c, Sym s when not (match c with Default _ -> true | _ -> false) ->
           if Sym.Map.mem s env then env else Sym.Map.add s (VConst c) env
         | _ -> env)
      | Sym s when BT.equal (IT.get_bt it) BT.Bool ->
        if Sym.Map.mem s env then env else Sym.Map.add s (VConst (Terms.Bool true)) env
      | Unop (Not, p) ->
        (match IT.get_term p with
         | Sym s when BT.equal (IT.get_bt p) BT.Bool ->
           if Sym.Map.mem s env then env else Sym.Map.add s (VConst (Terms.Bool false)) env
         | _ -> env)
      | _ -> env
    in
    List.fold_left harvest Sym.Map.empty its


  let rec default_val_for_bt (bt : BT.t) : mval option =
    match bt with
    | BT.Bits (sign, sz) -> Some (VConst (Terms.Bits ((sign, sz), Z.zero)))
    | BT.Integer -> Some (VConst (Terms.Z Z.zero))
    | BT.Bool -> Some (VConst (Terms.Bool false))
    | BT.Unit -> Some (VConst Terms.Unit)
    | BT.Alloc_id -> Some (VConst (Terms.Alloc_id Z.one))
    | BT.Record fs ->
      (* For Alloc.History record { base; size }: pick base=0, size=2^62 so all
         small pointer addresses [0x10000*i, 0x10000*i + sz] lie inside [base, base+size] *)
      let rec loop acc = function
        | [] -> Some (VRecord (List.rev acc))
        | (id, fbt) :: rest ->
          let v_opt =
            match (Id.get_string id, fbt) with
            | "base", BT.Bits (s, sz) ->
              Some (VConst (Terms.Bits ((s, sz), Z.zero)))
            | "size", BT.Bits (BT.Unsigned, sz) when sz >= 32 ->
              Some (VConst (Terms.Bits ((BT.Unsigned, sz), Z.shift_left Z.one (sz - 2))))
            | _ -> default_val_for_bt fbt
          in
          (match v_opt with Some v -> loop ((id, v) :: acc) rest | None -> None)
      in
      loop [] fs
    | BT.Map (_, vbt) ->
      Option.map (fun v -> VMap ([], v)) (default_val_for_bt vbt)
    | _ -> None


  let build_witness ~(globals : Global.t) (its : IT.t list) : mval Sym.Map.t =
    let fvs = IT.free_vars_bts_list its in
    let seeded = seed_from_assertions its in
    let ptr_idx = ref 1 in
    let num_idx = ref 1 in
    let base_env =
      Sym.Map.fold
        (fun sym bt acc ->
           if Sym.Map.mem sym acc then
             acc
           else (
             match bt with
             | BT.Loc () ->
               let i = !ptr_idx in
               incr ptr_idx;
               (* Distinct 64KB-aligned non-null pointers far from 0 and 2^64 *)
               let addr = Z.mul (Z.of_int i) (Z.of_int 0x10000) in
               Sym.Map.add sym (VConst (Terms.Pointer { alloc_id = Z.of_int i; addr })) acc
             | BT.Bits (sign, sz) ->
               let i = !num_idx in
               incr num_idx;
               let v = BT.normalise_to_range (sign, sz) (Z.of_int i) in
               Sym.Map.add sym (VConst (Terms.Bits ((sign, sz), v))) acc
             | BT.Integer ->
               let i = !num_idx in
               incr num_idx;
               Sym.Map.add sym (VConst (Terms.Z (Z.of_int i))) acc
             | BT.Bool -> Sym.Map.add sym (VConst (Terms.Bool false)) acc
             | BT.Alloc_id ->
               let i = !num_idx in
               incr num_idx;
               Sym.Map.add sym (VConst (Terms.Alloc_id (Z.of_int i))) acc
             | BT.Unit -> Sym.Map.add sym (VConst Terms.Unit) acc
             | _ ->
               (match default_val_for_bt bt with
                | Some v -> Sym.Map.add sym v acc
                | None -> acc)))
        fvs
        seeded
    in
    (* Propagate DAG variable equalities (e.g. Sym x == expr) so chains like
       LA == l0, l1 == l0 + 1, l2 == l1 + LB are satisfied by the concrete witness. *)
    let rec collect_eqs acc it =
      match IT.get_term it with
      | Binop (And, a, b) -> collect_eqs (collect_eqs acc a) b
      | Binop (EQ, a, b) -> (a, b) :: acc
      | _ -> acc
    in
    let eqs = List.fold_left collect_eqs [] its in
    let propagate_eqs env0 =
      (* First seed free vars that appear ONLY on RHS (roots) or unseeded to 0, then solve Sym = rhs *)
      let defined_syms =
        List.fold_left
          (fun acc (a, b) ->
             match (IT.get_term a, IT.get_term b) with
             | Sym s, _ when not (Sym.Map.mem s seeded) -> Sym.Set.add s acc
             | _, Sym s when not (Sym.Map.mem s seeded) -> Sym.Set.add s acc
             | _ -> acc)
          Sym.Set.empty
          eqs
      in
      (* Keep non-defined (root) vars from base_env; drop defined non-Loc vars so DAG propagation computes them *)
      let env_roots =
        Sym.Map.filter
          (fun s _ ->
             Sym.Map.mem s seeded
             || (not (Sym.Set.mem s defined_syms))
             ||
             match Sym.Map.find_opt s fvs with
             | Some (BT.Loc ()) | Some (BT.Map _) -> true
             | _ -> false)
          env0
      in
      let rec fixpoint iter env =
        if iter > 32 then
          env
        else (
          let changed = ref false in
          let env' =
            List.fold_left
              (fun acc (a, b) ->
                 match (IT.get_term a, IT.get_term b) with
                 | Sym s, _ when not (Sym.Map.mem s acc) ->
                   (match eval ~globals ~depth:0 acc b with
                    | Some v ->
                      changed := true;
                      Sym.Map.add s v acc
                    | None -> acc)
                 | _, Sym s when not (Sym.Map.mem s acc) ->
                   (match eval ~globals ~depth:0 acc a with
                    | Some v ->
                      changed := true;
                      Sym.Map.add s v acc
                    | None -> acc)
                 | _ -> acc)
              env
              eqs
          in
          if !changed then
            fixpoint (iter + 1) env'
          else (
            (* Pick one remaining unresolved sym from eqs, give it its base_env value, and continue *)
            let pick =
              Sym.Set.find_first_opt (fun s -> not (Sym.Map.mem s env')) defined_syms
            in
            match pick with
            | None -> env'
            | Some s ->
              (match Sym.Map.find_opt s env0 with
               | Some v -> fixpoint (iter + 1) (Sym.Map.add s v env')
               | None -> env')))
      in
      let solved = fixpoint 0 env_roots in
      (* Fill any remaining vars from env0 *)
      Sym.Map.union (fun _ a _ -> Some a) solved env0
    in
    let env_with_eqs =
      match eqs with [] -> base_env | _ -> propagate_eqs base_env
    in
    (* Second pass: populate map point-entries for assertions of the form
       MapGet(Sym m, key_expr) == val_expr (e.g. Alloc.History facts for stack vars). *)
    let rec harvest_maps env it =
      match IT.get_term it with
      | Binop (And, a, b) -> harvest_maps (harvest_maps env a) b
      | Binop (EQ, a, b) ->
        let try_pair lhs rhs =
          match IT.get_term lhs with
          | MapGet (IT (Sym m, _, _), k_expr) ->
            (match
               ( Sym.Map.find_opt m env,
                 eval ~globals ~depth:0 env k_expr,
                 eval ~globals ~depth:0 env rhs )
             with
             | Some (VMap (entries, def)), Some (VConst kc), Some vv ->
               Some (Sym.Map.add m (VMap ((kc, vv) :: entries, def)) env)
             | _ -> None)
          | _ -> None
        in
        (match try_pair a b with
         | Some env' -> env'
         | None -> (match try_pair b a with Some env' -> env' | None -> env))
      | _ -> env
    in
    List.fold_left harvest_maps env_with_eqs its


  let check_sat ~(globals : Global.t) (its : IT.t list) : bool =
    let env = build_witness ~globals its in
    List.for_all
      (fun it ->
         match eval ~globals ~depth:0 env it with
         | Some (VConst (Terms.Bool true)) -> true
         | _ -> false)
      its
end
