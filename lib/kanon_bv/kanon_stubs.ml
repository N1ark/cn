(* Minimal runtime support stubs for the standalone Kanon-generated BV/Bool
   module inside CN. Only [Bv_values.Shared] and [Symex.Var] run during
   simplification; [Smt] and [Bv_values.Pp] satisfy unused generated functions
   from encoding.kn and pp.kn. *)

module Symex = struct
  module Var = struct
    type t = int

    let equal = Int.equal

    let hash (x : int) = x

    let pp ft x = Format.fprintf ft "v%d" x

    let to_string x = "v" ^ Int.to_string x

    let to_int x = x
  end
end

module Smt = struct
  type sexp = unit

  let t_bool = ()

  let t_bits _ = ()

  let bool_k _ = ()

  let bool_not _ = ()

  let bool_and _ _ = ()

  let bool_or _ _ = ()

  let eq _ _ = ()

  let ite _ _ _ = ()

  let distinct _ = ()

  let bv_k _ _ = ()

  let atom _ = ()

  let bv_extract _ _ _ = ()

  let bv_sign_extend _ _ = ()

  let bv_zero_extend _ _ = ()

  let bv_not _ = ()

  let bv_neg _ = ()

  let bv_add _ _ = ()

  let bv_sub _ _ = ()

  let bv_mul _ _ = ()

  let bv_sdiv _ _ = ()

  let bv_udiv _ _ = ()

  let bv_srem _ _ = ()

  let bv_urem _ _ = ()

  let bv_smod _ _ = ()

  let bv_saddo _ _ = ()

  let bv_uaddo _ _ = ()

  let bv_ssubo _ _ = ()

  let bv_usubo _ _ = ()

  let bv_smulo _ _ = ()

  let bv_umulo _ _ = ()

  let bv_slt _ _ = ()

  let bv_ult _ _ = ()

  let bv_sleq _ _ = ()

  let bv_uleq _ _ = ()

  let bv_concat _ _ = ()

  let bv_and _ _ = ()

  let bv_or _ _ = ()

  let bv_xor _ _ = ()

  let bv_shl _ _ = ()

  let bv_lshr _ _ = ()

  let bv_ashr _ _ = ()
end

module Bv_values = struct
  module Shared = struct
    type checked =
      { signed : bool;
        unsigned : bool
      }

    let mask_cache : Z.t array = Array.init 256 (fun n -> Z.(pred (one lsl n)))

    let[@inline] mask_of_bits n =
      if n <= 255 then Array.unsafe_get mask_cache n else Z.(pred (one lsl n))

    let[@inline] bv_mask n z =
      let ni = Z.to_int n in
      if ni <= 0 then Z.zero else Z.logand z (mask_of_bits ni)
  end

  module Smt_helpers = struct
    let distinct_uf ~encode:_ ~sort_of_ty:_ ~tag:_ _ = ()
  end

  module Pp = struct
    let bool ft b = Format.pp_print_bool ft b

    let unop op pp ft x = Format.fprintf ft "(%s%a)" op pp x

    let binop op pp ft l r = Format.fprintf ft "(%a %s %a)" pp l op pp r

    let ite pp ft c t e = Format.fprintf ft "(%a ? %a : %a)" pp c pp t pp e

    let distinct pp _var_id ft xs =
      Format.fprintf
        ft
        "distinct(%a)"
        (Format.pp_print_list ~pp_sep:(fun ft () -> Format.fprintf ft ", ") pp)
        xs

    let t_bool ft = Format.pp_print_string ft "bool"

    let var ft v = Symex.Var.pp ft v

    let t_bv ft n = Format.fprintf ft "bv%s" (Z.to_string n)

    let bitvec ft z n = Format.fprintf ft "%s:%d" (Z.to_string z) n

    let bitvec_bits ft z n = Format.fprintf ft "%s:%s" (Z.to_string z) (Z.to_string n)

    let bv_of_bool pp ft n b = Format.fprintf ft "bv_of_bool(%s, %a)" (Z.to_string n) pp b

    let bv_extract pp ft f t x =
      Format.fprintf ft "extract(%s..%s, %a)" (Z.to_string f) (Z.to_string t) pp x

    let bv_extend pp ft s by x =
      Format.fprintf
        ft
        "%cext(%s, %a)"
        (if s then 's' else 'z')
        (Z.to_string by)
        pp
        x

    let neg pp ft _ck x = Format.fprintf ft "(-%a)" pp x

    let add pp ft _ck l r = Format.fprintf ft "(%a + %a)" pp l pp r

    let sub pp ft _ck l r = Format.fprintf ft "(%a - %a)" pp l pp r

    let mul pp ft _ck l r = Format.fprintf ft "(%a * %a)" pp l pp r

    let div pp ft s l r =
      Format.fprintf ft "(%a /%c %a)" pp l (if s then 's' else 'u') pp r

    let rem pp ft s l r =
      Format.fprintf ft "(%a rem%c %a)" pp l (if s then 's' else 'u') pp r

    let add_ovf pp ft s l r =
      Format.fprintf ft "add_ovf(%b, %a, %a)" s pp l pp r

    let sub_ovf pp ft s l r =
      Format.fprintf ft "sub_ovf(%b, %a, %a)" s pp l pp r

    let mul_ovf pp ft s l r =
      Format.fprintf ft "mul_ovf(%b, %a, %a)" s pp l pp r

    let lt pp ft s l r =
      Format.fprintf ft "(%a <%c %a)" pp l (if s then 's' else 'u') pp r

    let leq pp ft s l r =
      Format.fprintf ft "(%a <=%c %a)" pp l (if s then 's' else 'u') pp r
  end
end
