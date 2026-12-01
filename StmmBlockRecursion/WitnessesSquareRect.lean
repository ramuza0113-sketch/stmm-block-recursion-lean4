module

public import StmmBlockRecursion.CoupledRecursion

/-!
# Kernel-Verified Square and Rectangular `gg_up` / `gt` (`SYRK` & `TRMM`) Witnesses

Every decomposition in this module is verified directly in the Lean 4 kernel (`by decide` via
`isExactIntScheme_of_checkBool`, with zero `native_decide`, zero `sorry`, and zero custom axioms).
By `ggUp_to_ug_trilinear_duality`, each rectangular `gg_up` witness simultaneously yields an exact
integer `ug` (`TRMM`) decomposition of identical rank.
-/

@[expose] public section

namespace StmmBlockRecursion

/-- Square `⟨3,3,3 : 17⟩_gg_up` over `ℤ` (`q = 8` recursive diagonal calls). -/

def ggUp_3x3_r17_U (q : Fin 17) (i : Fin 9) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 3 then 1 else 0
  | 1 => match i.1 with | 1 => 1 | 2 => -1 | _ => 0
  | 2 => match i.1 with | 1 => 1 | 4 => 1 | 5 => -2 | _ => 0
  | 3 => match i.1 with | 1 => -1 | 5 => 1 | _ => 0
  | 4 => match i.1 with | 0 => -1 | 2 => 1 | _ => 0
  | 5 => match i.1 with | 0 => 1 | 1 => -1 | _ => 0
  | 6 => match i.1 with | 0 => -1 | 1 => -1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => -1 | _ => 0
  | 7 => match i.1 with | 0 => 1 | 1 => -1 | _ => 0
  | 8 => match i.1 with | 3 => 1 | 4 => -1 | 5 => 1 | _ => 0
  | 9 => match i.1 with | 0 => -1 | 3 => 1 | 6 => 1 | _ => 0
  | 10 => if i.1 == 2 then -1 else 0
  | 11 => match i.1 with | 0 => 1 | 3 => -1 | _ => 0
  | 12 => match i.1 with | 0 => 1 | 1 => 1 | 2 => -1 | 3 => -2 | 6 => -1 | 7 => -1 | 8 => 1 | _ => 0
  | 13 => match i.1 with | 1 => -1 | 3 => 1 | 7 => 1 | _ => 0
  | 14 => match i.1 with | 1 => 1 | 3 => -1 | _ => 0
  | 15 => match i.1 with | 3 => -1 | 4 => 1 | _ => 0
  | 16 => if i.1 == 1 then -1 else 0
  | _ => 0

def ggUp_3x3_r17_V (q : Fin 17) (i : Fin 9) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 2 => 1 | 5 => 1 | _ => 0
  | 1 => match i.1 with | 7 => -1 | 8 => 1 | _ => 0
  | 2 => match i.1 with | 4 => 1 | 8 => 1 | _ => 0
  | 3 => match i.1 with | 4 => 2 | 7 => 1 | 8 => 1 | _ => 0
  | 4 => match i.1 with | 0 => -1 | 2 => 1 | 3 => -1 | 5 => 1 | _ => 0
  | 5 => match i.1 with | 3 => -1 | 5 => 1 | _ => 0
  | 6 => if i.1 == 8 then 1 else 0
  | 7 => match i.1 with | 1 => -1 | 2 => 1 | _ => 0
  | 8 => if i.1 == 8 then 1 else 0
  | 9 => match i.1 with | 2 => 1 | 8 => 1 | _ => 0
  | 10 => match i.1 with | 0 => -1 | 2 => 1 | 3 => -1 | 5 => 1 | 6 => -1 | 8 => 1 | _ => 0
  | 11 => match i.1 with | 1 => 1 | 8 => 1 | _ => 0
  | 12 => if i.1 == 8 then 1 else 0
  | 13 => match i.1 with | 5 => 1 | 8 => 1 | _ => 0
  | 14 => match i.1 with | 1 => -1 | 2 => 1 | 5 => 1 | 8 => 1 | _ => 0
  | 15 => match i.1 with | 5 => 1 | 8 => 1 | _ => 0
  | 16 => match i.1 with | 1 => -1 | 2 => 1 | 4 => -1 | 5 => 1 | 7 => -1 | 8 => 1 | _ => 0
  | _ => 0

def ggUp_3x3_r17_W (q : Fin 17) (i : Fin 6) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | _ => 0
  | 1 => if i.1 == 1 then 1 else 0
  | 2 => if i.1 == 3 then 1 else 0
  | 3 => if i.1 == 3 then 1 else 0
  | 4 => if i.1 == 0 then 1 else 0
  | 5 => if i.1 == 0 then 1 else 0
  | 6 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 5 => 1 | _ => 0
  | 7 => match i.1 with | 0 => 1 | 2 => 1 | 5 => 1 | _ => 0
  | 8 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 0
  | 9 => if i.1 == 5 then 1 else 0
  | 10 => if i.1 == 0 then 1 else 0
  | 11 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 5 => 1 | _ => 0
  | 12 => if i.1 == 5 then 1 else 0
  | 13 => if i.1 == 5 then 1 else 0
  | 14 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 5 => 1 | _ => 0
  | 15 => if i.1 == 4 then 1 else 0
  | 16 => match i.1 with | 1 => 1 | 3 => 1 | _ => 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `ggUp_3x3_r17` (rank `17`). -/
theorem ggUp_3x3_r17_exact :
    IsExactIntScheme ggUp_3x3_r17_U ggUp_3x3_r17_V ggUp_3x3_r17_W (ggUpTensor 3 3 false false false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Square `⟨4,4,4 : 34⟩_gg_up` over `ℤ` (`q = 12` recursive diagonal calls, `γ = 22/37`). -/

def ggUp_4x4_r34_U (q : Fin 34) (i : Fin 16) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 1 => -1 | 3 => 1 | _ => 0
  | 1 => match i.1 with | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 2 | 4 => 1 | 5 => -1 | 6 => -1 | 7 => 2 | _ => 0
  | 2 => match i.1 with | 0 => 1 | 1 => 1 | 2 => -1 | 3 => -2 | _ => 0
  | 3 => match i.1 with | 1 => -1 | 2 => 1 | 5 => -1 | 6 => 1 | _ => 0
  | 4 => match i.1 with | 0 => -1 | 1 => -1 | 2 => 2 | 8 => 1 | 9 => 1 | 10 => -2 | _ => 0
  | 5 => match i.1 with | 6 => 1 | 7 => -1 | _ => 0
  | 6 => match i.1 with | 5 => 1 | 6 => -1 | _ => 0
  | 7 => match i.1 with | 1 => 1 | 3 => -1 | 5 => 1 | 7 => -1 | _ => 0
  | 8 => match i.1 with | 1 => -1 | 3 => 1 | 5 => -1 | 6 => 1 | _ => 0
  | 9 => match i.1 with | 3 => -1 | 6 => -1 | 11 => 1 | _ => 0
  | 10 => match i.1 with | 0 => 1 | 2 => -1 | 5 => -1 | 6 => 1 | 8 => -1 | 10 => 1 | _ => 0
  | 11 => match i.1 with | 1 => 1 | 2 => -1 | 5 => 1 | 6 => -1 | 9 => -1 | 10 => 1 | _ => 0
  | 12 => match i.1 with | 0 => -1 | 1 => -1 | 2 => 2 | 3 => 1 | _ => 0
  | 13 => match i.1 with | 0 => -1 | 1 => -1 | 2 => 1 | 3 => 1 | 4 => -1 | 5 => -1 | 6 => 3 | 7 => -1 | 12 => -1 | 13 => 1 | 14 => 1 | 15 => -1 | _ => 0
  | 14 => match i.1 with | 0 => -1 | 1 => -1 | 2 => 1 | 3 => 1 | 4 => -1 | 5 => -1 | 6 => 2 | 12 => -1 | 14 => 1 | _ => 0
  | 15 => match i.1 with | 1 => 1 | 3 => -1 | 5 => 1 | 6 => -1 | 8 => 1 | 10 => -1 | _ => 0
  | 16 => match i.1 with | 0 => -1 | 2 => 2 | 3 => 2 | _ => 0
  | 17 => match i.1 with | 0 => -1 | 1 => -1 | 2 => 1 | 4 => -1 | 5 => -1 | 6 => 2 | _ => 0
  | 18 => match i.1 with | 0 => 1 | 1 => 1 | 2 => -1 | 3 => -2 | 4 => 1 | 5 => 1 | 6 => -2 | 7 => -1 | 11 => 1 | _ => 0
  | 19 => match i.1 with | 0 => 1 | 1 => 1 | 2 => -2 | 4 => 1 | 5 => 1 | 6 => -2 | _ => 0
  | 20 => if i.1 == 2 then -1 else 0
  | 21 => match i.1 with | 0 => 1 | 1 => 1 | 2 => -1 | 4 => 1 | 5 => 1 | 6 => -1 | 11 => -1 | 12 => 1 | _ => 0
  | 22 => match i.1 with | 0 => 1 | 1 => 1 | 2 => -1 | _ => 0
  | 23 => if i.1 == 6 then -1 else 0
  | 24 => match i.1 with | 1 => -1 | 5 => -1 | 6 => 1 | _ => 0
  | 25 => match i.1 with | 6 => -1 | 7 => 1 | 14 => -1 | 15 => 1 | _ => 0
  | 26 => match i.1 with | 1 => -1 | 3 => 1 | 5 => -1 | 6 => 1 | 9 => 1 | 11 => -1 | _ => 0
  | 27 => match i.1 with | 0 => 1 | 1 => -1 | 2 => -1 | 5 => -1 | 6 => 1 | 8 => -1 | 10 => 1 | _ => 0
  | 28 => match i.1 with | 2 => -1 | 6 => -1 | 10 => 1 | _ => 0
  | 29 => match i.1 with | 0 => -1 | 1 => -1 | 2 => 1 | 3 => 1 | 4 => -1 | 5 => -1 | 6 => 2 | _ => 0
  | 30 => match i.1 with | 2 => -1 | 3 => 1 | _ => 0
  | 31 => match i.1 with | 4 => 1 | 5 => 1 | 6 => -2 | _ => 0
  | 32 => match i.1 with | 1 => 1 | 3 => -1 | 5 => 1 | 6 => -1 | 11 => 1 | _ => 0
  | 33 => if i.1 == 2 then 1 else 0
  | _ => 0

def ggUp_4x4_r34_V (q : Fin 34) (i : Fin 16) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 1 => -1 | 5 => 1 | _ => 0
  | 1 => match i.1 with | 1 => 1 | 5 => 1 | 9 => 1 | 13 => 1 | _ => 0
  | 2 => match i.1 with | 0 => -2 | 1 => -1 | 2 => -1 | 3 => 1 | 4 => 1 | 6 => 1 | 12 => -1 | 14 => 1 | _ => 0
  | 3 => match i.1 with | 1 => -1 | 3 => 2 | 5 => 1 | 11 => 1 | 13 => 1 | 14 => 1 | _ => 0
  | 4 => if i.1 == 6 then 1 else 0
  | 5 => match i.1 with | 14 => -1 | 15 => 1 | _ => 0
  | 6 => match i.1 with | 2 => 1 | 3 => -1 | 6 => -1 | 7 => 1 | _ => 0
  | 7 => match i.1 with | 1 => 2 | 5 => 2 | 9 => 2 | 13 => 1 | 14 => -1 | 15 => 1 | _ => 0
  | 8 => match i.1 with | 1 => 1 | 5 => -1 | 13 => -1 | 14 => -1 | 15 => 1 | _ => 0
  | 9 => match i.1 with | 3 => 1 | 7 => 1 | 11 => 1 | 14 => -1 | 15 => 1 | _ => 0
  | 10 => match i.1 with | 2 => -1 | 3 => 1 | 6 => 1 | _ => 0
  | 11 => match i.1 with | 3 => 1 | 11 => 1 | _ => 0
  | 12 => match i.1 with | 0 => -2 | 1 => -2 | 12 => -1 | 14 => 1 | _ => 0
  | 13 => if i.1 == 7 then 1 else 0
  | 14 => match i.1 with | 11 => 1 | 15 => 1 | _ => 0
  | 15 => if i.1 == 3 then 1 else 0
  | 16 => match i.1 with | 0 => -1 | 2 => -1 | 4 => 1 | 6 => 1 | _ => 0
  | 17 => match i.1 with | 2 => -1 | 3 => 1 | 5 => 1 | 9 => 1 | 13 => 1 | _ => 0
  | 18 => if i.1 == 14 then 1 else 0
  | 19 => match i.1 with | 3 => 1 | 5 => 1 | 9 => 1 | 13 => 1 | 14 => 1 | _ => 0
  | 20 => match i.1 with | 0 => -4 | 1 => -2 | 4 => 1 | 6 => 1 | 8 => -1 | 10 => 1 | 12 => -1 | 14 => 1 | _ => 0
  | 21 => match i.1 with | 3 => 1 | 7 => 1 | 11 => 1 | 15 => 1 | _ => 0
  | 22 => match i.1 with | 1 => -1 | 2 => -1 | 3 => 1 | _ => 0
  | 23 => match i.1 with | 2 => -1 | 3 => 1 | 6 => -1 | 7 => 1 | 10 => -1 | 11 => 1 | 14 => -1 | 15 => 1 | _ => 0
  | 24 => match i.1 with | 2 => 1 | 3 => 1 | 6 => -1 | 7 => 1 | 11 => 1 | 15 => 1 | _ => 0
  | 25 => match i.1 with | 7 => 1 | 15 => 1 | _ => 0
  | 26 => match i.1 with | 3 => 1 | 7 => 1 | 11 => 1 | _ => 0
  | 27 => match i.1 with | 2 => -1 | 6 => 1 | _ => 0
  | 28 => match i.1 with | 2 => 1 | 6 => 1 | 10 => 1 | _ => 0
  | 29 => match i.1 with | 3 => 1 | 14 => 1 | _ => 0
  | 30 => match i.1 with | 1 => -1 | 3 => 1 | 5 => 1 | 13 => 1 | 14 => 1 | _ => 0
  | 31 => match i.1 with | 2 => -1 | 3 => 1 | _ => 0
  | 32 => match i.1 with | 3 => 1 | 7 => 1 | 11 => 1 | 15 => 1 | _ => 0
  | 33 => match i.1 with | 2 => 1 | 3 => 1 | 5 => 1 | 9 => 1 | 10 => 1 | 13 => 1 | 14 => 1 | _ => 0
  | _ => 0

def ggUp_4x4_r34_W (q : Fin 34) (i : Fin 10) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 1 => -1 | 4 => 1 | _ => 0
  | 1 => if i.1 == 4 then 1 else 0
  | 2 => if i.1 == 0 then 1 else 0
  | 3 => match i.1 with | 3 => 1 | 8 => 1 | _ => 0
  | 4 => if i.1 == 7 then 1 else 0
  | 5 => match i.1 with | 4 => -1 | 6 => -1 | 9 => 1 | _ => 0
  | 6 => match i.1 with | 3 => -1 | 6 => 1 | _ => 0
  | 7 => if i.1 == 4 then 1 else 0
  | 8 => match i.1 with | 3 => 1 | 4 => 1 | 8 => 1 | _ => 0
  | 9 => match i.1 with | 5 => -1 | 6 => -1 | 7 => -1 | 9 => 1 | _ => 0
  | 10 => match i.1 with | 0 => -1 | 2 => 1 | 3 => 1 | 5 => -1 | 6 => -1 | 7 => 1 | _ => 0
  | 11 => if i.1 == 8 then 1 else 0
  | 12 => if i.1 == 0 then 1 else 0
  | 13 => if i.1 == 9 then 1 else 0
  | 14 => if i.1 == 9 then 1 else 0
  | 15 => match i.1 with | 0 => -1 | 2 => 1 | 3 => 1 | 5 => -1 | 6 => -1 | 7 => 1 | 8 => 1 | _ => 0
  | 16 => if i.1 == 0 then 1 else 0
  | 17 => match i.1 with | 0 => 1 | 1 => -1 | 2 => 1 | 4 => 1 | 7 => 1 | _ => 0
  | 18 => match i.1 with | 5 => -1 | 6 => -1 | 9 => 1 | _ => 0
  | 19 => match i.1 with | 0 => 1 | 1 => -1 | 2 => 1 | 7 => 1 | _ => 0
  | 20 => if i.1 == 0 then 1 else 0
  | 21 => if i.1 == 9 then 1 else 0
  | 22 => match i.1 with | 0 => 1 | 1 => -1 | 4 => 1 | _ => 0
  | 23 => match i.1 with | 5 => 1 | 7 => 1 | _ => 0
  | 24 => match i.1 with | 3 => -1 | 5 => 1 | 6 => 1 | 7 => 1 | _ => 0
  | 25 => if i.1 == 9 then 1 else 0
  | 26 => if i.1 == 8 then 1 else 0
  | 27 => match i.1 with | 0 => 1 | 2 => -1 | 3 => -1 | 5 => 1 | 6 => 1 | _ => 0
  | 28 => if i.1 == 7 then 1 else 0
  | 29 => match i.1 with | 0 => 1 | 1 => -1 | 2 => 1 | 5 => -1 | 6 => -1 | 7 => 1 | 9 => 1 | _ => 0
  | 30 => match i.1 with | 1 => 1 | 3 => 1 | 8 => 1 | _ => 0
  | 31 => match i.1 with | 0 => 1 | 1 => -1 | 2 => 1 | 4 => 1 | 5 => -1 | 7 => 1 | _ => 0
  | 32 => match i.1 with | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | _ => 0
  | 33 => match i.1 with | 0 => 1 | 2 => 1 | 7 => 1 | _ => 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `ggUp_4x4_r34` (rank `34`). -/
theorem ggUp_4x4_r34_exact :
    IsExactIntScheme ggUp_4x4_r34_U ggUp_4x4_r34_V ggUp_4x4_r34_W (ggUpTensor 4 4 false false false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Corner-excluded `⟨4,4,4 : 26⟩_gg_upc` over `ℤ` (`26 + 8 = 34`, `q = 4 + 8 = 12`). -/

def ggUpc_4x4_r26_U (q : Fin 26) (i : Fin 16) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 0 => -1 | 3 => 1 | 4 => 1 | 5 => -1 | 9 => 1 | 11 => -1 | _ => 0
  | 1 => match i.1 with | 0 => 1 | 3 => -1 | 6 => -2 | 8 => -1 | 10 => 2 | 11 => 1 | _ => 0
  | 2 => match i.1 with | 4 => -1 | 7 => 1 | _ => 0
  | 3 => match i.1 with | 0 => -1 | 2 => 1 | 3 => 1 | _ => 0
  | 4 => match i.1 with | 0 => 1 | 2 => -1 | 4 => 1 | 7 => -1 | _ => 0
  | 5 => match i.1 with | 0 => -1 | 2 => 1 | 4 => -1 | 5 => 1 | 9 => -1 | 11 => 1 | _ => 0
  | 6 => match i.1 with | 0 => 1 | 2 => -1 | 4 => -1 | 6 => 1 | _ => 0
  | 7 => match i.1 with | 0 => 1 | 2 => -1 | 4 => 1 | 5 => -1 | 8 => -1 | 10 => 2 | _ => 0
  | 8 => match i.1 with | 4 => 1 | 6 => -1 | 7 => -1 | _ => 0
  | 9 => if i.1 == 2 then 1 else 0
  | 10 => match i.1 with | 0 => 1 | 2 => -1 | 4 => -1 | 5 => 1 | 9 => -1 | 10 => 1 | _ => 0
  | 11 => match i.1 with | 0 => 1 | 1 => -1 | 4 => -1 | 5 => 1 | _ => 0
  | 12 => match i.1 with | 0 => -1 | 3 => 1 | 6 => 1 | 8 => 1 | 10 => -1 | 11 => -1 | _ => 0
  | 13 => match i.1 with | 0 => -1 | 2 => 1 | 4 => 1 | 5 => -1 | _ => 0
  | 14 => match i.1 with | 0 => 1 | 1 => 1 | 2 => -2 | 3 => -1 | _ => 0
  | 15 => match i.1 with | 4 => -1 | 5 => 1 | 7 => 1 | _ => 0
  | 16 => match i.1 with | 0 => -1 | 2 => 1 | 6 => 1 | 8 => 1 | 10 => -2 | _ => 0
  | 17 => match i.1 with | 0 => -2 | 2 => 2 | 4 => 1 | 5 => -1 | 8 => 1 | 9 => 1 | 10 => -2 | _ => 0
  | 18 => match i.1 with | 1 => 1 | 2 => -1 | 3 => -1 | 4 => -1 | 5 => 1 | 9 => -1 | 11 => 1 | _ => 0
  | 19 => match i.1 with | 0 => -1 | 3 => 1 | 4 => 1 | 7 => -1 | _ => 0
  | 20 => match i.1 with | 2 => 1 | 4 => -1 | 7 => 1 | _ => 0
  | 21 => match i.1 with | 0 => 1 | 2 => -1 | _ => 0
  | 22 => match i.1 with | 2 => -1 | 4 => -1 | 5 => 1 | _ => 0
  | 23 => match i.1 with | 4 => -1 | 5 => 1 | _ => 0
  | 24 => match i.1 with | 0 => 1 | 2 => -1 | 4 => 2 | 6 => -2 | 7 => -1 | 8 => -1 | 10 => 2 | _ => 0
  | 25 => match i.1 with | 2 => -1 | 6 => 1 | _ => 0
  | _ => 0

def ggUpc_4x4_r26_V (q : Fin 26) (i : Fin 16) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 7 => 1 | 14 => 1 | _ => 0
  | 1 => match i.1 with | 3 => 2 | 7 => 1 | 11 => 1 | 15 => 1 | _ => 0
  | 2 => match i.1 with | 1 => 1 | 3 => 1 | 5 => 1 | 7 => 1 | 9 => 1 | 14 => 1 | 15 => 1 | _ => 0
  | 3 => match i.1 with | 5 => 1 | 13 => 1 | 14 => -1 | 15 => 1 | _ => 0
  | 4 => match i.1 with | 3 => 1 | 7 => 1 | 14 => 1 | 15 => 1 | _ => 0
  | 5 => if i.1 == 14 then 1 else 0
  | 6 => match i.1 with | 2 => -1 | 3 => 1 | 6 => -1 | 7 => 1 | 14 => -1 | 15 => 1 | _ => 0
  | 7 => match i.1 with | 2 => 1 | 6 => 1 | 10 => 1 | 14 => 1 | _ => 0
  | 8 => match i.1 with | 2 => -1 | 3 => 1 | 6 => -1 | 7 => 1 | 9 => -1 | 14 => -1 | 15 => 1 | _ => 0
  | 9 => match i.1 with | 1 => 1 | 3 => 1 | 5 => 1 | 7 => 2 | 9 => 1 | 11 => 1 | 14 => 1 | _ => 0
  | 10 => match i.1 with | 2 => 2 | 10 => 1 | _ => 0
  | 11 => match i.1 with | 6 => -1 | 7 => 1 | _ => 0
  | 12 => match i.1 with | 3 => 2 | 11 => 1 | _ => 0
  | 13 => match i.1 with | 1 => 1 | 2 => -1 | 3 => 1 | 6 => -1 | 7 => 1 | 13 => 1 | 14 => -1 | 15 => 1 | _ => 0
  | 14 => if i.1 == 5 then 1 else 0
  | 15 => match i.1 with | 1 => 1 | 2 => -1 | 3 => 1 | 5 => 1 | 6 => -1 | 7 => 1 | 13 => 1 | 14 => -1 | 15 => 1 | _ => 0
  | 16 => match i.1 with | 2 => 1 | 3 => 1 | 6 => 1 | 7 => 1 | 10 => 1 | 14 => 1 | 15 => 1 | _ => 0
  | 17 => match i.1 with | 2 => 2 | 6 => 1 | 10 => 1 | 14 => 1 | _ => 0
  | 18 => if i.1 == 7 then 1 else 0
  | 19 => match i.1 with | 14 => -1 | 15 => 1 | _ => 0
  | 20 => match i.1 with | 1 => -1 | 5 => -1 | 9 => -1 | 14 => -1 | 15 => 1 | _ => 0
  | 21 => match i.1 with | 1 => 1 | 3 => 1 | 7 => 1 | 13 => 1 | 14 => 1 | 15 => 1 | _ => 0
  | 22 => match i.1 with | 2 => 1 | 6 => 1 | 7 => 1 | 10 => 1 | 14 => 1 | _ => 0
  | 23 => match i.1 with | 1 => 1 | 3 => 1 | 6 => 1 | 7 => 1 | 10 => 1 | 13 => 1 | 15 => 1 | _ => 0
  | 24 => match i.1 with | 3 => 1 | 7 => 1 | 15 => 1 | _ => 0
  | 25 => match i.1 with | 2 => -1 | 3 => 1 | 6 => -1 | 7 => 1 | 10 => -1 | 11 => 1 | 14 => -1 | 15 => 1 | _ => 0
  | _ => 0

def ggUpc_4x4_r26_W (q : Fin 26) (i : Fin 10) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 2 => 1 | 3 => 1 | 8 => 1 | _ => 0
  | 1 => if i.1 == 8 then 1 else 0
  | 2 => match i.1 with | 1 => -1 | 3 => 1 | 4 => -1 | 6 => 1 | 8 => 1 | _ => 0
  | 3 => if i.1 == 1 then 1 else 0
  | 4 => match i.1 with | 1 => -1 | 3 => 1 | 4 => -1 | 5 => -1 | 8 => 1 | _ => 0
  | 5 => match i.1 with | 2 => 1 | 3 => 1 | 7 => 1 | 8 => 1 | _ => 0
  | 6 => match i.1 with | 4 => 1 | 5 => 1 | _ => 0
  | 7 => match i.1 with | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | _ => 0
  | 8 => if i.1 == 4 then 1 else 0
  | 9 => match i.1 with | 3 => 1 | 6 => 1 | 8 => 1 | _ => 0
  | 10 => if i.1 == 7 then 1 else 0
  | 11 => if i.1 == 2 then 1 else 0
  | 12 => if i.1 == 8 then 1 else 0
  | 13 => match i.1 with | 2 => 1 | 4 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | 14 => if i.1 == 1 then 1 else 0
  | 15 => if i.1 == 4 then 1 else 0
  | 16 => match i.1 with | 5 => 1 | 6 => 1 | 8 => 1 | _ => 0
  | 17 => if i.1 == 7 then 1 else 0
  | 18 => match i.1 with | 2 => 1 | 3 => 1 | _ => 0
  | 19 => match i.1 with | 1 => -1 | 3 => 1 | 8 => 1 | _ => 0
  | 20 => match i.1 with | 1 => -1 | 3 => 1 | 6 => 1 | 8 => 1 | _ => 0
  | 21 => match i.1 with | 1 => 1 | 2 => 1 | 4 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | 22 => match i.1 with | 2 => -1 | 6 => 1 | 8 => 1 | _ => 0
  | 23 => match i.1 with | 2 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | 24 => match i.1 with | 5 => 1 | 6 => 1 | _ => 0
  | 25 => match i.1 with | 6 => 1 | 8 => 1 | _ => 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `ggUpc_4x4_r26` (rank `26`). -/
theorem ggUpc_4x4_r26_exact :
    IsExactIntScheme ggUpc_4x4_r26_U ggUpc_4x4_r26_V ggUpc_4x4_r26_W (ggUpTensor 4 4 true true false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Corner-excluded `⟨4,4,4 : 26⟩_gtc` over `ℤ` (`26 + 8 = 34`, `q_gt = 8, q_gg_up = 4`). -/

def gtc_4x4_r26_U (q : Fin 26) (i : Fin 16) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 0 => 1 | 1 => 1 | 3 => -1 | 4 => -1 | 5 => -1 | 7 => 1 | _ => 0
  | 1 => if i.1 == 2 then -1 else 0
  | 2 => match i.1 with | 1 => -1 | 2 => -1 | 3 => 2 | 4 => -1 | 5 => -1 | 7 => 1 | 9 => 1 | 10 => 1 | 11 => -1 | _ => 0
  | 3 => match i.1 with | 1 => -1 | 2 => -1 | 3 => 2 | 4 => -1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => -2 | _ => 0
  | 4 => match i.1 with | 0 => -1 | 1 => 1 | 2 => 1 | 3 => -1 | 4 => 1 | 5 => 1 | 7 => -1 | 9 => -1 | 10 => -1 | 11 => 1 | _ => 0
  | 5 => match i.1 with | 0 => -1 | 4 => 1 | _ => 0
  | 6 => match i.1 with | 0 => -1 | 2 => 1 | 4 => 1 | 6 => -1 | _ => 0
  | 7 => match i.1 with | 0 => -1 | 2 => 1 | 8 => 1 | 10 => -1 | _ => 0
  | 8 => match i.1 with | 1 => 1 | 2 => 1 | 3 => -2 | 4 => 1 | 5 => 1 | 7 => -1 | 8 => -1 | 9 => -2 | 10 => -1 | 11 => 3 | _ => 0
  | 9 => match i.1 with | 4 => -1 | 5 => -2 | 7 => 3 | _ => 0
  | 10 => match i.1 with | 4 => 1 | 5 => 1 | 7 => -1 | _ => 0
  | 11 => match i.1 with | 4 => 1 | 5 => 2 | 6 => 1 | 7 => -3 | _ => 0
  | 12 => match i.1 with | 1 => -1 | 2 => -1 | 3 => 2 | 4 => -1 | 6 => 1 | _ => 0
  | 13 => match i.1 with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => -3 | _ => 0
  | 14 => match i.1 with | 1 => 1 | 2 => 1 | 3 => -2 | 5 => -1 | 6 => -1 | 7 => 2 | _ => 0
  | 15 => match i.1 with | 0 => 1 | 2 => -1 | 4 => -1 | 5 => -1 | 7 => 1 | 9 => 1 | 10 => 1 | 11 => -1 | _ => 0
  | 16 => match i.1 with | 1 => -1 | 2 => -1 | 3 => 2 | 4 => -1 | 5 => -1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => -2 | _ => 0
  | 17 => match i.1 with | 1 => -1 | 2 => -1 | 3 => 2 | 4 => -1 | 5 => -1 | 7 => 1 | _ => 0
  | 18 => match i.1 with | 1 => 1 | 2 => 1 | 3 => -2 | _ => 0
  | 19 => match i.1 with | 1 => 1 | 2 => 1 | 3 => -2 | 9 => -1 | 10 => -1 | 11 => 2 | _ => 0
  | 20 => match i.1 with | 4 => 1 | 6 => -1 | _ => 0
  | 21 => match i.1 with | 1 => -1 | 2 => -1 | 3 => 2 | 4 => -2 | 5 => -1 | 7 => 2 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => -2 | _ => 0
  | 22 => if i.1 == 0 then -1 else 0
  | 23 => match i.1 with | 0 => 1 | 4 => -1 | 5 => -1 | 7 => 1 | _ => 0
  | 24 => match i.1 with | 0 => 1 | 4 => -1 | 6 => 1 | _ => 0
  | 25 => match i.1 with | 4 => 1 | 8 => -1 | _ => 0
  | _ => 0

def gtc_4x4_r26_V (q : Fin 26) (i : Fin 16) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 9 => 2 | 11 => 1 | _ => 0
  | 1 => match i.1 with | 5 => 3 | 6 => -1 | 7 => 1 | 9 => 1 | 10 => 1 | 11 => 1 | _ => 0
  | 2 => match i.1 with | 13 => 1 | 14 => 1 | 15 => 1 | _ => 0
  | 3 => match i.1 with | 9 => -1 | 11 => -1 | 12 => 1 | 14 => 1 | 15 => 1 | _ => 0
  | 4 => match i.1 with | 9 => -2 | 11 => -1 | 13 => 2 | 15 => 1 | _ => 0
  | 5 => match i.1 with | 8 => 1 | 9 => -1 | 10 => 1 | _ => 0
  | 6 => match i.1 with | 9 => 1 | 10 => 1 | 11 => 1 | _ => 0
  | 7 => match i.1 with | 9 => 1 | 10 => -1 | 13 => -1 | 14 => 1 | _ => 0
  | 8 => match i.1 with | 13 => -1 | 14 => 1 | _ => 0
  | 9 => match i.1 with | 4 => 1 | 5 => -1 | 6 => 1 | _ => 0
  | 10 => match i.1 with | 5 => -3 | 7 => -2 | 9 => 1 | 11 => 1 | 12 => 1 | 13 => 1 | 14 => 1 | 15 => 1 | _ => 0
  | 11 => match i.1 with | 4 => 1 | 5 => -2 | 6 => 1 | 7 => -1 | 9 => 1 | 11 => 1 | _ => 0
  | 12 => match i.1 with | 9 => 1 | 11 => 1 | 14 => 1 | _ => 0
  | 13 => match i.1 with | 5 => 2 | 7 => 1 | _ => 0
  | 14 => match i.1 with | 9 => 1 | 11 => 1 | _ => 0
  | 15 => match i.1 with | 9 => 2 | 11 => 1 | 13 => -1 | 14 => 1 | _ => 0
  | 16 => match i.1 with | 12 => 1 | 13 => -1 | 14 => 1 | _ => 0
  | 17 => match i.1 with | 5 => -3 | 7 => -2 | 9 => 1 | 11 => 1 | _ => 0
  | 18 => match i.1 with | 5 => -3 | 7 => -2 | 9 => 1 | 11 => 1 | 14 => 1 | _ => 0
  | 19 => match i.1 with | 12 => 1 | 13 => 1 | 15 => 1 | _ => 0
  | 20 => match i.1 with | 4 => 1 | 5 => -2 | 7 => -1 | 9 => 1 | 11 => 1 | 14 => 1 | _ => 0
  | 21 => match i.1 with | 9 => -1 | 11 => -1 | 13 => 1 | 15 => 1 | _ => 0
  | 22 => match i.1 with | 4 => 1 | 5 => -2 | 7 => -1 | 8 => -1 | 12 => 1 | 13 => 1 | 14 => 1 | 15 => 1 | _ => 0
  | 23 => match i.1 with | 9 => -2 | 11 => -1 | 12 => 1 | 13 => 1 | 14 => 1 | 15 => 1 | _ => 0
  | 24 => match i.1 with | 4 => 1 | 5 => -2 | 7 => -1 | 9 => 1 | 10 => 1 | 11 => 1 | _ => 0
  | 25 => match i.1 with | 8 => -1 | 10 => -1 | 11 => -1 | 12 => 1 | 14 => 1 | 15 => 1 | _ => 0
  | _ => 0

def gtc_4x4_r26_W (q : Fin 26) (i : Fin 10) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 2 => 1 | 3 => 1 | _ => 0
  | 1 => if i.1 == 1 then 1 else 0
  | 2 => match i.1 with | 3 => 1 | 8 => 1 | _ => 0
  | 3 => match i.1 with | 6 => -1 | 7 => 1 | _ => 0
  | 4 => if i.1 == 3 then 1 else 0
  | 5 => match i.1 with | 5 => 1 | 7 => 1 | _ => 0
  | 6 => match i.1 with | 1 => 1 | 2 => 1 | 7 => 1 | _ => 0
  | 7 => if i.1 == 7 then 1 else 0
  | 8 => match i.1 with | 7 => 1 | 8 => 1 | _ => 0
  | 9 => if i.1 == 4 then 1 else 0
  | 10 => match i.1 with | 2 => 1 | 3 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | _ => 0
  | 11 => if i.1 == 4 then 1 else 0
  | 12 => match i.1 with | 1 => 1 | 2 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | _ => 0
  | 13 => if i.1 == 1 then 1 else 0
  | 14 => match i.1 with | 4 => 1 | 5 => 1 | 6 => 1 | _ => 0
  | 15 => match i.1 with | 3 => -1 | 7 => 1 | _ => 0
  | 16 => match i.1 with | 6 => 1 | 8 => 1 | _ => 0
  | 17 => match i.1 with | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | _ => 0
  | 18 => match i.1 with | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | _ => 0
  | 19 => match i.1 with | 7 => 1 | 8 => 1 | _ => 0
  | 20 => match i.1 with | 1 => 1 | 2 => 1 | 4 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | 21 => if i.1 == 6 then 1 else 0
  | 22 => match i.1 with | 2 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | 23 => match i.1 with | 2 => 1 | 3 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | 24 => match i.1 with | 1 => 1 | 2 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | 25 => if i.1 == 7 then 1 else 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `gtc_4x4_r26` (rank `26`). -/
theorem gtc_4x4_r26_exact :
    IsExactIntScheme gtc_4x4_r26_U gtc_4x4_r26_V gtc_4x4_r26_W (gtTensor 4 4 true true) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Strict-upper-output `⟨4,4,4 : 22⟩_gg_upd` over `ℤ` (naive `24 -> 22`). -/

def ggUpd_4x4_r22_U (q : Fin 22) (i : Fin 16) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 4 => 1 | 6 => -1 | 8 => -1 | _ => 0
  | 1 => match i.1 with | 3 => -1 | 5 => -1 | _ => 0
  | 2 => match i.1 with | 5 => -1 | 7 => 1 | _ => 0
  | 3 => match i.1 with | 1 => 1 | 3 => -1 | _ => 0
  | 4 => match i.1 with | 1 => 1 | 5 => 1 | _ => 0
  | 5 => match i.1 with | 5 => -1 | 7 => 1 | 9 => 1 | 11 => -1 | _ => 0
  | 6 => match i.1 with | 9 => -1 | 10 => 1 | _ => 0
  | 7 => match i.1 with | 0 => -1 | 1 => 1 | 2 => 1 | 3 => -1 | _ => 0
  | 8 => match i.1 with | 0 => -1 | 2 => 1 | _ => 0
  | 9 => match i.1 with | 2 => 1 | 6 => 1 | _ => 0
  | 10 => match i.1 with | 1 => -1 | 3 => 1 | _ => 0
  | 11 => if i.1 == 8 then 1 else 0
  | 12 => if i.1 == 5 then 1 else 0
  | 13 => if i.1 == 0 then 1 else 0
  | 14 => match i.1 with | 0 => -1 | 3 => -1 | _ => 0
  | 15 => match i.1 with | 0 => -1 | 4 => -1 | _ => 0
  | 16 => match i.1 with | 0 => -1 | 3 => -1 | _ => 0
  | 17 => if i.1 == 3 then 1 else 0
  | 18 => if i.1 == 6 then 1 else 0
  | 19 => match i.1 with | 0 => 1 | 6 => 1 | _ => 0
  | 20 => match i.1 with | 5 => 1 | 7 => -1 | 11 => 1 | _ => 0
  | 21 => match i.1 with | 3 => 1 | 7 => 1 | _ => 0
  | _ => 0

def ggUpd_4x4_r22_V (q : Fin 22) (i : Fin 16) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 3 then 1 else 0
  | 1 => match i.1 with | 6 => -1 | 7 => 1 | 15 => 1 | _ => 0
  | 2 => if i.1 == 15 then 1 else 0
  | 3 => match i.1 with | 5 => -1 | 6 => -1 | 7 => 1 | 9 => 1 | _ => 0
  | 4 => if i.1 == 6 then 1 else 0
  | 5 => match i.1 with | 7 => 1 | 11 => 1 | _ => 0
  | 6 => if i.1 == 11 then 1 else 0
  | 7 => if i.1 == 9 then 1 else 0
  | 8 => if i.1 == 10 then 1 else 0
  | 9 => match i.1 with | 10 => -1 | 11 => 1 | _ => 0
  | 10 => match i.1 with | 5 => -1 | 9 => 1 | _ => 0
  | 11 => if i.1 == 3 then 1 else 0
  | 12 => match i.1 with | 7 => 1 | 15 => 1 | _ => 0
  | 13 => match i.1 with | 1 => 1 | 2 => 1 | 5 => -1 | 6 => -1 | 7 => 1 | 9 => 1 | 10 => 1 | 13 => -1 | 14 => -1 | 15 => 1 | _ => 0
  | 14 => match i.1 with | 2 => 1 | 10 => 1 | _ => 0
  | 15 => match i.1 with | 2 => -1 | 3 => 1 | _ => 0
  | 16 => match i.1 with | 5 => -1 | 6 => -1 | 7 => 1 | 13 => -1 | 14 => -1 | 15 => 1 | _ => 0
  | 17 => match i.1 with | 2 => 1 | 6 => -1 | 7 => 1 | 10 => 1 | 14 => -1 | 15 => 1 | _ => 0
  | 18 => match i.1 with | 3 => 1 | 11 => 1 | _ => 0
  | 19 => match i.1 with | 3 => 1 | 10 => 1 | _ => 0
  | 20 => match i.1 with | 7 => 1 | 11 => 1 | 15 => 1 | _ => 0
  | 21 => if i.1 == 14 then 1 else 0
  | _ => 0

def ggUpd_4x4_r22_W (q : Fin 22) (i : Fin 10) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 5 => 1 | 6 => 1 | _ => 0
  | 1 => match i.1 with | 2 => -1 | 3 => -1 | 5 => 1 | _ => 0
  | 2 => match i.1 with | 6 => 1 | 8 => 1 | _ => 0
  | 3 => if i.1 == 3 then 1 else 0
  | 4 => match i.1 with | 2 => 1 | 3 => 1 | _ => 0
  | 5 => if i.1 == 8 then 1 else 0
  | 6 => if i.1 == 8 then 1 else 0
  | 7 => if i.1 == 1 then 1 else 0
  | 8 => match i.1 with | 2 => 1 | 3 => 1 | _ => 0
  | 9 => if i.1 == 3 then 1 else 0
  | 10 => match i.1 with | 1 => 1 | 3 => 1 | _ => 0
  | 11 => match i.1 with | 5 => 1 | 6 => 1 | 8 => 1 | _ => 0
  | 12 => match i.1 with | 2 => -1 | 3 => -1 | 5 => 1 | 6 => 1 | _ => 0
  | 13 => if i.1 == 1 then 1 else 0
  | 14 => match i.1 with | 1 => 1 | 2 => -1 | 5 => 1 | _ => 0
  | 15 => if i.1 == 5 then 1 else 0
  | 16 => if i.1 == 1 then 1 else 0
  | 17 => match i.1 with | 1 => 1 | 2 => -1 | 5 => 1 | _ => 0
  | 18 => match i.1 with | 3 => -1 | 6 => 1 | _ => 0
  | 19 => match i.1 with | 3 => 1 | 5 => 1 | _ => 0
  | 20 => if i.1 == 8 then 1 else 0
  | 21 => if i.1 == 5 then 1 else 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `ggUpd_4x4_r22` (rank `22`). -/
theorem ggUpd_4x4_r22_exact :
    IsExactIntScheme ggUpd_4x4_r22_U ggUpd_4x4_r22_V ggUpd_4x4_r22_W (ggUpTensor 4 4 false false true) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Rectangular `⟨3,2,3 : 11⟩_gg_up` over `ℤ` (naive `12 -> 11`, `q = 4`). -/

def ggUp_3x2x3_r11_U (q : Fin 11) (i : Fin 6) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 1 => -1 | 5 => 1 | _ => 0
  | 1 => if i.1 == 1 then 1 else 0
  | 2 => match i.1 with | 0 => 1 | 1 => -1 | _ => 0
  | 3 => match i.1 with | 1 => -1 | 4 => 1 | _ => 0
  | 4 => match i.1 with | 1 => -1 | 2 => 1 | _ => 0
  | 5 => if i.1 == 2 then 1 else 0
  | 6 => match i.1 with | 0 => -1 | 2 => 1 | _ => 0
  | 7 => match i.1 with | 0 => 1 | 1 => -1 | _ => 0
  | 8 => match i.1 with | 1 => -1 | 3 => 1 | _ => 0
  | 9 => if i.1 == 1 then 1 else 0
  | 10 => match i.1 with | 2 => -1 | 3 => 1 | _ => 0
  | _ => 0

def ggUp_3x2x3_r11_V (q : Fin 11) (i : Fin 6) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 5 then 1 else 0
  | 1 => match i.1 with | 0 => 1 | 3 => 1 | _ => 0
  | 2 => if i.1 == 0 then 1 else 0
  | 3 => if i.1 == 2 then 1 else 0
  | 4 => match i.1 with | 2 => 1 | 4 => 1 | _ => 0
  | 5 => match i.1 with | 1 => 1 | 4 => 1 | _ => 0
  | 6 => match i.1 with | 1 => -1 | 2 => 1 | _ => 0
  | 7 => if i.1 == 2 then 1 else 0
  | 8 => match i.1 with | 4 => -1 | 5 => 1 | _ => 0
  | 9 => match i.1 with | 2 => 1 | 5 => 1 | _ => 0
  | 10 => if i.1 == 4 then 1 else 0
  | _ => 0

def ggUp_3x2x3_r11_W (q : Fin 11) (i : Fin 6) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 5 then 1 else 0
  | 1 => if i.1 == 0 then 1 else 0
  | 2 => if i.1 == 0 then 1 else 0
  | 3 => if i.1 == 5 then 1 else 0
  | 4 => match i.1 with | 1 => -1 | 4 => 1 | _ => 0
  | 5 => match i.1 with | 1 => 1 | 3 => 1 | _ => 0
  | 6 => if i.1 == 1 then 1 else 0
  | 7 => match i.1 with | 1 => 1 | 2 => 1 | _ => 0
  | 8 => if i.1 == 4 then 1 else 0
  | 9 => match i.1 with | 2 => 1 | 4 => 1 | 5 => 1 | _ => 0
  | 10 => match i.1 with | 3 => 1 | 4 => 1 | _ => 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `ggUp_3x2x3_r11` (rank `11`). -/
theorem ggUp_3x2x3_r11_exact :
    IsExactIntScheme ggUp_3x2x3_r11_U ggUp_3x2x3_r11_V ggUp_3x2x3_r11_W (ggUpTensor 3 2 false false false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Rectangular `⟨3,2,3 : 11⟩_gt` (`SYRK`) over `ℤ` (naive `12 -> 11`, `q_up = 4`). -/

def gt_3x2x3_r11_U (q : Fin 11) (i : Fin 6) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 0 => -1 | 1 => 1 | _ => 0
  | 1 => match i.1 with | 0 => -1 | 4 => 1 | _ => 0
  | 2 => if i.1 == 3 then 1 else 0
  | 3 => if i.1 == 0 then 1 else 0
  | 4 => match i.1 with | 0 => -1 | 2 => 1 | _ => 0
  | 5 => match i.1 with | 0 => -1 | 3 => 1 | _ => 0
  | 6 => match i.1 with | 0 => -1 | 5 => 1 | _ => 0
  | 7 => match i.1 with | 0 => -1 | 1 => 1 | _ => 0
  | 8 => if i.1 == 0 then 1 else 0
  | 9 => match i.1 with | 1 => -1 | 3 => 1 | _ => 0
  | 10 => match i.1 with | 2 => 1 | 3 => -1 | _ => 0
  | _ => 0

def gt_3x2x3_r11_V (q : Fin 11) (i : Fin 6) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 1 then 1 else 0
  | 1 => if i.1 == 4 then 1 else 0
  | 2 => match i.1 with | 2 => 1 | 3 => 1 | _ => 0
  | 3 => match i.1 with | 4 => 1 | 5 => 1 | _ => 0
  | 4 => match i.1 with | 2 => -1 | 4 => 1 | _ => 0
  | 5 => match i.1 with | 2 => 1 | 5 => 1 | _ => 0
  | 6 => if i.1 == 5 then 1 else 0
  | 7 => if i.1 == 5 then 1 else 0
  | 8 => match i.1 with | 0 => 1 | 1 => 1 | _ => 0
  | 9 => match i.1 with | 3 => -1 | 5 => 1 | _ => 0
  | 10 => if i.1 == 2 then 1 else 0
  | _ => 0

def gt_3x2x3_r11_W (q : Fin 11) (i : Fin 6) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 0 then 1 else 0
  | 1 => if i.1 == 5 then 1 else 0
  | 2 => match i.1 with | 1 => 1 | 3 => 1 | _ => 0
  | 3 => match i.1 with | 2 => 1 | 4 => 1 | 5 => 1 | _ => 0
  | 4 => if i.1 == 4 then 1 else 0
  | 5 => match i.1 with | 1 => -1 | 4 => 1 | _ => 0
  | 6 => if i.1 == 5 then 1 else 0
  | 7 => match i.1 with | 1 => 1 | 2 => 1 | _ => 0
  | 8 => if i.1 == 0 then 1 else 0
  | 9 => if i.1 == 1 then 1 else 0
  | 10 => match i.1 with | 3 => 1 | 4 => 1 | _ => 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `gt_3x2x3_r11` (rank `11`). -/
theorem gt_3x2x3_r11_exact :
    IsExactIntScheme gt_3x2x3_r11_U gt_3x2x3_r11_V gt_3x2x3_r11_W (gtTensor 3 2 false false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Rectangular `⟨4,2,4 : 18⟩_gg_up` over `ℤ` (naive `20 -> 18`, `q = 5`). -/

def ggUp_4x2x4_r18_U (q : Fin 18) (i : Fin 8) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 0 => 1 | 1 => 1 | 2 => -1 | _ => 0
  | 1 => match i.1 with | 3 => 1 | 5 => -1 | _ => 0
  | 2 => match i.1 with | 3 => -1 | 7 => 1 | _ => 0
  | 3 => match i.1 with | 0 => 1 | 2 => -1 | 4 => 1 | _ => 0
  | 4 => if i.1 == 5 then 1 else 0
  | 5 => match i.1 with | 0 => -1 | 2 => 1 | 5 => 1 | _ => 0
  | 6 => match i.1 with | 0 => -1 | 4 => -1 | 6 => 1 | _ => 0
  | 7 => match i.1 with | 4 => -1 | 5 => -1 | _ => 0
  | 8 => if i.1 == 0 then 1 else 0
  | 9 => match i.1 with | 0 => 1 | 2 => -1 | _ => 0
  | 10 => if i.1 == 0 then 1 else 0
  | 11 => if i.1 == 2 then 1 else 0
  | 12 => if i.1 == 1 then 1 else 0
  | 13 => if i.1 == 1 then 1 else 0
  | 14 => if i.1 == 1 then 1 else 0
  | 15 => match i.1 with | 0 => 1 | 1 => 1 | _ => 0
  | 16 => if i.1 == 3 then -1 else 0
  | 17 => match i.1 with | 0 => -1 | 1 => -1 | 2 => 1 | 3 => 1 | _ => 0
  | _ => 0

def ggUp_4x2x4_r18_V (q : Fin 18) (i : Fin 8) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 1 => -1 | 6 => 1 | _ => 0
  | 1 => if i.1 == 7 then 1 else 0
  | 2 => if i.1 == 7 then 1 else 0
  | 3 => if i.1 == 3 then 1 else 0
  | 4 => match i.1 with | 2 => 1 | 3 => -1 | 6 => -1 | 7 => 1 | _ => 0
  | 5 => match i.1 with | 2 => -1 | 3 => 1 | 6 => 1 | _ => 0
  | 6 => if i.1 == 3 then 1 else 0
  | 7 => match i.1 with | 2 => -1 | 3 => 1 | _ => 0
  | 8 => if i.1 == 3 then 1 else 0
  | 9 => match i.1 with | 2 => -1 | 6 => 1 | _ => 0
  | 10 => if i.1 == 0 then 1 else 0
  | 11 => match i.1 with | 1 => -1 | 2 => 1 | _ => 0
  | 12 => match i.1 with | 1 => -1 | 4 => -1 | 5 => 1 | _ => 0
  | 13 => if i.1 == 7 then 1 else 0
  | 14 => if i.1 == 4 then 1 else 0
  | 15 => if i.1 == 1 then 1 else 0
  | 16 => match i.1 with | 5 => -1 | 6 => 1 | _ => 0
  | 17 => if i.1 == 6 then 1 else 0
  | _ => 0

def ggUp_4x2x4_r18_W (q : Fin 18) (i : Fin 10) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 2 => 1 | 4 => 1 | 5 => 1 | _ => 0
  | 1 => match i.1 with | 6 => 1 | 9 => 1 | _ => 0
  | 2 => if i.1 == 9 then 1 else 0
  | 3 => match i.1 with | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 4 => match i.1 with | 6 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 5 => match i.1 with | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 6 => if i.1 == 9 then 1 else 0
  | 7 => if i.1 == 7 then 1 else 0
  | 8 => match i.1 with | 3 => 1 | 6 => 1 | 9 => 1 | _ => 0
  | 9 => match i.1 with | 2 => -1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 10 => if i.1 == 0 then 1 else 0
  | 11 => match i.1 with | 2 => 1 | 5 => 1 | _ => 0
  | 12 => if i.1 == 1 then 1 else 0
  | 13 => if i.1 == 3 then 1 else 0
  | 14 => match i.1 with | 0 => 1 | 1 => 1 | _ => 0
  | 15 => match i.1 with | 1 => 1 | 2 => 1 | 4 => 1 | 5 => 1 | _ => 0
  | 16 => if i.1 == 4 then 1 else 0
  | 17 => match i.1 with | 4 => 1 | 5 => 1 | _ => 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `ggUp_4x2x4_r18` (rank `18`). -/
theorem ggUp_4x2x4_r18_exact :
    IsExactIntScheme ggUp_4x2x4_r18_U ggUp_4x2x4_r18_V ggUp_4x2x4_r18_W (ggUpTensor 4 2 false false false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Rectangular `⟨4,2,4 : 18⟩_gt` (`SYRK`) over `ℤ` (naive `20 -> 18`, `q_up = 5`). -/

def gt_4x2x4_r18_U (q : Fin 18) (i : Fin 8) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 2 => 1 | 3 => -1 | 4 => -1 | 5 => 1 | _ => 0
  | 1 => if i.1 == 5 then -1 else 0
  | 2 => match i.1 with | 0 => 1 | 3 => -1 | _ => 0
  | 3 => match i.1 with | 2 => -1 | 3 => 1 | 4 => 1 | _ => 0
  | 4 => match i.1 with | 2 => 1 | 4 => -1 | _ => 0
  | 5 => match i.1 with | 0 => 1 | 1 => -2 | _ => 0
  | 6 => match i.1 with | 0 => 1 | 1 => -1 | 6 => -1 | 7 => 1 | _ => 0
  | 7 => if i.1 == 3 then 1 else 0
  | 8 => if i.1 == 1 then 1 else 0
  | 9 => if i.1 == 0 then -1 else 0
  | 10 => match i.1 with | 1 => 1 | 3 => -1 | _ => 0
  | 11 => if i.1 == 4 then 1 else 0
  | 12 => match i.1 with | 2 => 1 | 3 => -1 | _ => 0
  | 13 => match i.1 with | 1 => 1 | 2 => -1 | 4 => 1 | _ => 0
  | 14 => match i.1 with | 0 => -1 | 1 => 1 | _ => 0
  | 15 => if i.1 == 7 then 1 else 0
  | 16 => match i.1 with | 6 => 1 | 7 => -1 | _ => 0
  | 17 => match i.1 with | 0 => -1 | 2 => 1 | _ => 0
  | _ => 0

def gt_4x2x4_r18_V (q : Fin 18) (i : Fin 8) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 7 then 1 else 0
  | 1 => match i.1 with | 5 => -1 | 7 => 1 | _ => 0
  | 2 => match i.1 with | 3 => -1 | 4 => 1 | 5 => 1 | _ => 0
  | 3 => match i.1 with | 4 => 1 | 7 => 1 | _ => 0
  | 4 => match i.1 with | 6 => 1 | 7 => 1 | _ => 0
  | 5 => match i.1 with | 0 => 1 | 3 => -1 | 5 => 1 | _ => 0
  | 6 => if i.1 == 6 then 1 else 0
  | 7 => match i.1 with | 4 => 1 | 5 => 1 | _ => 0
  | 8 => match i.1 with | 0 => 2 | 1 => 1 | 3 => -1 | 5 => 1 | _ => 0
  | 9 => match i.1 with | 2 => -1 | 3 => -1 | 4 => 1 | 5 => 1 | _ => 0
  | 10 => if i.1 == 3 then 1 else 0
  | 11 => match i.1 with | 4 => -1 | 6 => 1 | _ => 0
  | 12 => if i.1 == 4 then 1 else 0
  | 13 => match i.1 with | 6 => 1 | 7 => 1 | _ => 0
  | 14 => match i.1 with | 3 => -1 | 5 => 1 | _ => 0
  | 15 => match i.1 with | 6 => 1 | 7 => 1 | _ => 0
  | 16 => if i.1 == 6 then 1 else 0
  | 17 => if i.1 == 2 then 1 else 0
  | _ => 0

def gt_4x2x4_r18_W (q : Fin 18) (i : Fin 10) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 7 => 1 | 8 => 1 | _ => 0
  | 1 => if i.1 == 7 then 1 else 0
  | 2 => match i.1 with | 1 => 1 | 2 => 1 | 4 => 1 | _ => 0
  | 3 => match i.1 with | 6 => 1 | 7 => 1 | 8 => 1 | _ => 0
  | 4 => match i.1 with | 3 => 1 | 6 => 1 | _ => 0
  | 5 => if i.1 == 0 then 1 else 0
  | 6 => if i.1 == 3 then 1 else 0
  | 7 => match i.1 with | 1 => 1 | 2 => 1 | 4 => 1 | 5 => 1 | _ => 0
  | 8 => if i.1 == 0 then 1 else 0
  | 9 => match i.1 with | 1 => 1 | 4 => 1 | _ => 0
  | 10 => match i.1 with | 1 => 1 | 2 => 1 | _ => 0
  | 11 => match i.1 with | 6 => 1 | 8 => 1 | _ => 0
  | 12 => match i.1 with | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | _ => 0
  | 13 => if i.1 == 3 then 1 else 0
  | 14 => match i.1 with | 0 => 1 | 2 => 1 | _ => 0
  | 15 => if i.1 == 9 then 1 else 0
  | 16 => match i.1 with | 3 => 1 | 9 => 1 | _ => 0
  | 17 => if i.1 == 4 then 1 else 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `gt_4x2x4_r18` (rank `18`). -/
theorem gt_4x2x4_r18_exact :
    IsExactIntScheme gt_4x2x4_r18_U gt_4x2x4_r18_V gt_4x2x4_r18_W (gtTensor 4 2 false false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Rectangular `⟨3,4,3 : 22⟩_gg_up` over `ℤ` (naive `24 -> 22`, `q = 7`). -/

def ggUp_3x4x3_r22_U (q : Fin 22) (i : Fin 12) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 1 => -1 | 3 => 1 | 5 => 1 | 7 => -1 | _ => 0
  | 1 => match i.1 with | 0 => 1 | 2 => -1 | 3 => 1 | 9 => 1 | 11 => -1 | _ => 0
  | 2 => match i.1 with | 0 => 2 | 2 => -2 | 8 => -1 | 9 => 1 | 10 => 1 | _ => 0
  | 3 => match i.1 with | 0 => 1 | 3 => -1 | 5 => -1 | 7 => 1 | _ => 0
  | 4 => if i.1 == 6 then 1 else 0
  | 5 => if i.1 == 1 then 1 else 0
  | 6 => if i.1 == 3 then 1 else 0
  | 7 => match i.1 with | 5 => -1 | 7 => 1 | _ => 0
  | 8 => match i.1 with | 1 => 1 | 2 => -1 | 3 => 1 | _ => 0
  | 9 => match i.1 with | 0 => 1 | 3 => -1 | 4 => -1 | 7 => 1 | _ => 0
  | 10 => match i.1 with | 0 => -1 | 6 => 1 | _ => 0
  | 11 => match i.1 with | 4 => -1 | 5 => 1 | _ => 0
  | 12 => match i.1 with | 4 => 1 | 6 => -1 | _ => 0
  | 13 => match i.1 with | 0 => -1 | 2 => 1 | _ => 0
  | 14 => match i.1 with | 2 => -1 | 6 => 1 | _ => 0
  | 15 => match i.1 with | 0 => -2 | 2 => 2 | 3 => -1 | 8 => 1 | 9 => -1 | 10 => -1 | 11 => 1 | _ => 0
  | 16 => match i.1 with | 1 => -1 | 2 => 1 | _ => 0
  | 17 => match i.1 with | 0 => 1 | 2 => -1 | 10 => 1 | _ => 0
  | 18 => match i.1 with | 0 => 1 | 3 => -1 | _ => 0
  | 19 => if i.1 == 0 then 1 else 0
  | 20 => match i.1 with | 1 => 1 | 2 => -1 | _ => 0
  | 21 => match i.1 with | 0 => -1 | 4 => 1 | _ => 0
  | _ => 0

def ggUp_3x4x3_r22_V (q : Fin 22) (i : Fin 12) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 4 => -1 | 5 => 1 | _ => 0
  | 1 => match i.1 with | 2 => 1 | 5 => 1 | _ => 0
  | 2 => match i.1 with | 5 => 1 | 11 => 1 | _ => 0
  | 3 => match i.1 with | 4 => 1 | 5 => -1 | 10 => 1 | _ => 0
  | 4 => match i.1 with | 1 => 1 | 4 => 1 | 7 => 1 | 10 => 1 | _ => 0
  | 5 => match i.1 with | 3 => 1 | 6 => 1 | _ => 0
  | 6 => if i.1 == 11 then 1 else 0
  | 7 => if i.1 == 10 then 1 else 0
  | 8 => match i.1 with | 0 => 1 | 9 => 1 | _ => 0
  | 9 => match i.1 with | 4 => -1 | 5 => 1 | 10 => -1 | 11 => 1 | _ => 0
  | 10 => match i.1 with | 1 => 1 | 4 => 1 | 8 => 1 | 10 => 1 | _ => 0
  | 11 => match i.1 with | 4 => 1 | 10 => 1 | _ => 0
  | 12 => match i.1 with | 1 => 1 | 4 => 1 | 10 => 1 | _ => 0
  | 13 => match i.1 with | 5 => 1 | 8 => 1 | _ => 0
  | 14 => match i.1 with | 7 => -1 | 8 => 1 | _ => 0
  | 15 => match i.1 with | 2 => 1 | 5 => 1 | 11 => 1 | _ => 0
  | 16 => match i.1 with | 0 => 1 | 6 => 1 | 9 => 1 | _ => 0
  | 17 => match i.1 with | 2 => 1 | 8 => 1 | _ => 0
  | 18 => if i.1 == 0 then 1 else 0
  | 19 => match i.1 with | 2 => 1 | 5 => 1 | 8 => 1 | _ => 0
  | 20 => match i.1 with | 0 => 1 | 5 => 1 | 6 => 1 | 9 => 1 | _ => 0
  | 21 => match i.1 with | 1 => -1 | 2 => 1 | 4 => -1 | 5 => 1 | 10 => -1 | 11 => 1 | _ => 0
  | _ => 0

def ggUp_3x4x3_r22_W (q : Fin 22) (i : Fin 6) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 1 then 1 else 0
  | 1 => if i.1 == 5 then 1 else 0
  | 2 => if i.1 == 5 then 1 else 0
  | 3 => match i.1 with | 1 => -1 | 4 => 1 | _ => 0
  | 4 => match i.1 with | 1 => 1 | 3 => 1 | _ => 0
  | 5 => if i.1 == 0 then 1 else 0
  | 6 => match i.1 with | 2 => 1 | 4 => 1 | 5 => 1 | _ => 0
  | 7 => match i.1 with | 1 => 1 | 3 => 1 | _ => 0
  | 8 => if i.1 == 0 then 1 else 0
  | 9 => if i.1 == 4 then 1 else 0
  | 10 => match i.1 with | 1 => -1 | 4 => 1 | _ => 0
  | 11 => match i.1 with | 3 => 1 | 4 => 1 | _ => 0
  | 12 => match i.1 with | 3 => 1 | 4 => 1 | _ => 0
  | 13 => match i.1 with | 1 => 1 | 2 => 1 | 5 => 1 | _ => 0
  | 14 => if i.1 == 1 then 1 else 0
  | 15 => if i.1 == 5 then 1 else 0
  | 16 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0
  | 17 => if i.1 == 5 then 1 else 0
  | 18 => if i.1 == 0 then 1 else 0
  | 19 => match i.1 with | 2 => 1 | 4 => 1 | _ => 0
  | 20 => match i.1 with | 1 => 1 | 2 => 1 | _ => 0
  | 21 => if i.1 == 4 then 1 else 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `ggUp_3x4x3_r22` (rank `22`). -/
theorem ggUp_3x4x3_r22_exact :
    IsExactIntScheme ggUp_3x4x3_r22_U ggUp_3x4x3_r22_V ggUp_3x4x3_r22_W (ggUpTensor 3 4 false false false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Rectangular `⟨3,4,3 : 22⟩_gt` (`SYRK`) over `ℤ` (naive `24 -> 22`, `q_gt = 1, q_up = 9`). -/

def gt_3x4x3_r22_U (q : Fin 22) (i : Fin 12) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 1 then 1 else 0
  | 1 => match i.1 with | 0 => -1 | 4 => 1 | _ => 0
  | 2 => match i.1 with | 0 => 1 | 3 => -1 | _ => 0
  | 3 => match i.1 with | 2 => 1 | 6 => -1 | 9 => 1 | 10 => -1 | _ => 0
  | 4 => if i.1 == 5 then -1 else 0
  | 5 => match i.1 with | 4 => 1 | 5 => -1 | 6 => -1 | _ => 0
  | 6 => match i.1 with | 2 => -1 | 6 => 1 | 10 => 1 | _ => 0
  | 7 => if i.1 == 0 then -1 else 0
  | 8 => match i.1 with | 0 => 1 | 1 => -1 | 2 => -1 | _ => 0
  | 9 => match i.1 with | 0 => -1 | 1 => 1 | 4 => 1 | 5 => -1 | _ => 0
  | 10 => match i.1 with | 2 => 1 | 6 => -1 | _ => 0
  | 11 => match i.1 with | 0 => 1 | 3 => -1 | _ => 0
  | 12 => match i.1 with | 3 => -1 | 7 => 1 | _ => 0
  | 13 => match i.1 with | 0 => -1 | 1 => 1 | 3 => 1 | _ => 0
  | 14 => if i.1 == 3 then 1 else 0
  | 15 => match i.1 with | 6 => 1 | 7 => -1 | _ => 0
  | 16 => match i.1 with | 0 => 1 | 4 => -1 | 5 => 1 | _ => 0
  | 17 => match i.1 with | 2 => 1 | 3 => -1 | _ => 0
  | 18 => match i.1 with | 9 => -1 | 11 => 1 | _ => 0
  | 19 => if i.1 == 8 then 1 else 0
  | 20 => if i.1 == 6 then 1 else 0
  | 21 => match i.1 with | 3 => 1 | 6 => -1 | _ => 0
  | _ => 0

def gt_3x4x3_r22_V (q : Fin 22) (i : Fin 12) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 5 then 1 else 0
  | 1 => match i.1 with | 8 => 1 | 9 => 1 | _ => 0
  | 2 => if i.1 == 4 then 1 else 0
  | 3 => match i.1 with | 9 => 1 | 11 => 1 | _ => 0
  | 4 => match i.1 with | 4 => -1 | 5 => -1 | 8 => 1 | 9 => 1 | _ => 0
  | 5 => match i.1 with | 4 => -1 | 8 => 1 | _ => 0
  | 6 => match i.1 with | 9 => 1 | 10 => 1 | 11 => 1 | _ => 0
  | 7 => match i.1 with | 0 => -1 | 2 => -1 | 3 => -1 | 4 => 1 | 6 => 1 | 7 => 1 | _ => 0
  | 8 => match i.1 with | 2 => -1 | 6 => 1 | _ => 0
  | 9 => if i.1 == 9 then 1 else 0
  | 10 => if i.1 == 10 then 1 else 0
  | 11 => match i.1 with | 1 => 1 | 2 => -1 | 3 => -1 | 6 => 1 | 7 => 1 | _ => 0
  | 12 => if i.1 == 11 then 1 else 0
  | 13 => match i.1 with | 1 => 1 | 2 => -1 | 6 => 1 | _ => 0
  | 14 => match i.1 with | 4 => 1 | 6 => 1 | 7 => 1 | _ => 0
  | 15 => match i.1 with | 7 => -1 | 11 => 1 | _ => 0
  | 16 => match i.1 with | 4 => -1 | 8 => 1 | 9 => 1 | _ => 0
  | 17 => if i.1 == 6 then 1 else 0
  | 18 => if i.1 == 11 then 1 else 0
  | 19 => if i.1 == 8 then 1 else 0
  | 20 => match i.1 with | 4 => -1 | 6 => -1 | 7 => -1 | 8 => 1 | 10 => 1 | 11 => 1 | _ => 0
  | 21 => match i.1 with | 6 => -1 | 7 => -1 | 11 => 1 | _ => 0
  | _ => 0

def gt_3x4x3_r22_W (q : Fin 22) (i : Fin 6) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 1 then 1 else 0
  | 1 => match i.1 with | 3 => 1 | 4 => 1 | _ => 0
  | 2 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | _ => 0
  | 3 => if i.1 == 5 then 1 else 0
  | 4 => if i.1 == 3 then 1 else 0
  | 5 => match i.1 with | 2 => 1 | 4 => 1 | _ => 0
  | 6 => if i.1 == 5 then 1 else 0
  | 7 => if i.1 == 0 then 1 else 0
  | 8 => if i.1 == 0 then 1 else 0
  | 9 => if i.1 == 2 then 1 else 0
  | 10 => match i.1 with | 2 => 1 | 5 => 1 | _ => 0
  | 11 => if i.1 == 0 then 1 else 0
  | 12 => match i.1 with | 3 => 1 | 4 => 1 | _ => 0
  | 13 => if i.1 == 0 then 1 else 0
  | 14 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | _ => 0
  | 15 => if i.1 == 3 then 1 else 0
  | 16 => match i.1 with | 2 => 1 | 3 => 1 | 4 => 1 | _ => 0
  | 17 => match i.1 with | 0 => 1 | 1 => 1 | _ => 0
  | 18 => if i.1 == 5 then 1 else 0
  | 19 => if i.1 == 5 then 1 else 0
  | 20 => match i.1 with | 2 => 1 | 4 => 1 | _ => 0
  | 21 => match i.1 with | 2 => 1 | 3 => 1 | 4 => 1 | _ => 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `gt_3x4x3_r22` (rank `22`). -/
theorem gt_3x4x3_r22_exact :
    IsExactIntScheme gt_3x4x3_r22_U gt_3x4x3_r22_V gt_3x4x3_r22_W (gtTensor 3 4 false false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Rectangular `⟨4,3,4 : 27⟩_gg_up` over `ℤ` (naive `30 -> 27`, `q = 9`). -/

def ggUp_4x3x4_r27_U (q : Fin 27) (i : Fin 12) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 0 => -1 | 1 => -1 | 6 => 1 | 7 => 1 | _ => 0
  | 1 => match i.1 with | 3 => 1 | 5 => -1 | 6 => -1 | _ => 0
  | 2 => match i.1 with | 0 => -1 | 3 => 1 | 5 => -1 | _ => 0
  | 3 => if i.1 == 1 then -1 else 0
  | 4 => match i.1 with | 1 => -1 | 7 => 1 | 8 => -1 | _ => 0
  | 5 => match i.1 with | 2 => -1 | 5 => 1 | _ => 0
  | 6 => match i.1 with | 0 => -1 | 1 => -1 | 3 => 1 | 4 => 1 | _ => 0
  | 7 => match i.1 with | 0 => -1 | 3 => 1 | 4 => 1 | _ => 0
  | 8 => match i.1 with | 1 => 1 | 7 => -1 | _ => 0
  | 9 => match i.1 with | 3 => 1 | 5 => -1 | 6 => -1 | 9 => -1 | 11 => 1 | _ => 0
  | 10 => if i.1 == 2 then 1 else 0
  | 11 => if i.1 == 4 then 1 else 0
  | 12 => if i.1 == 8 then 1 else 0
  | 13 => if i.1 == 0 then 1 else 0
  | 14 => if i.1 == 4 then 1 else 0
  | 15 => match i.1 with | 4 => -1 | 7 => 1 | 8 => -1 | _ => 0
  | 16 => match i.1 with | 0 => -1 | 1 => -1 | 2 => 1 | _ => 0
  | 17 => match i.1 with | 3 => -1 | 5 => 1 | 6 => 1 | 9 => 1 | 10 => 1 | 11 => -1 | _ => 0
  | 18 => match i.1 with | 0 => -1 | 1 => -1 | 2 => 1 | 3 => 1 | 5 => -1 | 7 => 1 | 8 => -1 | _ => 0
  | 19 => match i.1 with | 4 => -1 | 6 => 1 | _ => 0
  | 20 => if i.1 == 5 then 1 else 0
  | 21 => match i.1 with | 2 => -1 | 3 => 1 | 4 => 1 | _ => 0
  | 22 => if i.1 == 2 then 1 else 0
  | 23 => match i.1 with | 0 => 1 | 3 => -1 | _ => 0
  | 24 => match i.1 with | 5 => -1 | 10 => -1 | 11 => 1 | _ => 0
  | 25 => if i.1 == 1 then 1 else 0
  | 26 => match i.1 with | 1 => 1 | 2 => -1 | _ => 0
  | _ => 0

def ggUp_4x3x4_r27_V (q : Fin 27) (i : Fin 12) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 2 then 1 else 0
  | 1 => if i.1 == 3 then 1 else 0
  | 2 => match i.1 with | 3 => 1 | 10 => -1 | 11 => 1 | _ => 0
  | 3 => match i.1 with | 1 => 1 | 4 => -1 | 6 => 1 | 8 => -1 | 9 => 1 | _ => 0
  | 4 => match i.1 with | 7 => 1 | 10 => -1 | 11 => 1 | _ => 0
  | 5 => if i.1 == 9 then 1 else 0
  | 6 => match i.1 with | 5 => -1 | 6 => 1 | _ => 0
  | 7 => match i.1 with | 1 => 1 | 5 => -1 | 6 => 1 | _ => 0
  | 8 => match i.1 with | 2 => 1 | 6 => -1 | 7 => 1 | 10 => -1 | 11 => 1 | _ => 0
  | 9 => match i.1 with | 7 => 1 | 11 => 1 | _ => 0
  | 10 => match i.1 with | 1 => 1 | 9 => 1 | _ => 0
  | 11 => match i.1 with | 1 => -1 | 5 => 1 | _ => 0
  | 12 => match i.1 with | 7 => 1 | 11 => 1 | _ => 0
  | 13 => if i.1 == 2 then 1 else 0
  | 14 => match i.1 with | 3 => 1 | 7 => 1 | _ => 0
  | 15 => if i.1 == 7 then 1 else 0
  | 16 => match i.1 with | 0 => -1 | 2 => 1 | _ => 0
  | 17 => match i.1 with | 3 => 1 | 7 => 1 | 11 => 1 | _ => 0
  | 18 => match i.1 with | 10 => -1 | 11 => 1 | _ => 0
  | 19 => if i.1 == 3 then 1 else 0
  | 20 => match i.1 with | 3 => 1 | 11 => 1 | _ => 0
  | 21 => if i.1 == 1 then 1 else 0
  | 22 => match i.1 with | 1 => -1 | 9 => -1 | 10 => 1 | _ => 0
  | 23 => match i.1 with | 1 => 1 | 2 => -1 | 3 => 1 | 5 => -1 | 6 => 1 | 10 => -1 | 11 => 1 | _ => 0
  | 24 => match i.1 with | 3 => 1 | 11 => 1 | _ => 0
  | 25 => if i.1 == 6 then 1 else 0
  | 26 => match i.1 with | 0 => -1 | 1 => 1 | 2 => 1 | 8 => -1 | 9 => 1 | _ => 0
  | _ => 0

def ggUp_4x3x4_r27_W (q : Fin 27) (i : Fin 10) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 7 then 1 else 0
  | 1 => match i.1 with | 3 => 1 | 6 => 1 | 9 => 1 | _ => 0
  | 2 => match i.1 with | 3 => -1 | 5 => 1 | _ => 0
  | 3 => if i.1 == 0 then 1 else 0
  | 4 => match i.1 with | 3 => -1 | 7 => 1 | _ => 0
  | 5 => if i.1 == 4 then 1 else 0
  | 6 => if i.1 == 1 then 1 else 0
  | 7 => match i.1 with | 1 => -1 | 5 => 1 | _ => 0
  | 8 => if i.1 == 7 then 1 else 0
  | 9 => if i.1 == 9 then 1 else 0
  | 10 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | _ => 0
  | 11 => match i.1 with | 4 => 1 | 5 => 1 | _ => 0
  | 12 => match i.1 with | 7 => 1 | 8 => 1 | _ => 0
  | 13 => match i.1 with | 0 => 1 | 2 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | 14 => match i.1 with | 3 => 1 | 6 => 1 | 8 => 1 | _ => 0
  | 15 => match i.1 with | 3 => 1 | 8 => 1 | _ => 0
  | 16 => if i.1 == 0 then 1 else 0
  | 17 => if i.1 == 9 then 1 else 0
  | 18 => if i.1 == 3 then 1 else 0
  | 19 => match i.1 with | 3 => 1 | 6 => 1 | 8 => 1 | _ => 0
  | 20 => match i.1 with | 5 => 1 | 6 => 1 | 9 => 1 | _ => 0
  | 21 => match i.1 with | 1 => 1 | 4 => 1 | _ => 0
  | 22 => match i.1 with | 2 => 1 | 3 => 1 | _ => 0
  | 23 => if i.1 == 5 then 1 else 0
  | 24 => if i.1 == 9 then 1 else 0
  | 25 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 7 => 1 | _ => 0
  | 26 => if i.1 == 0 then 1 else 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `ggUp_4x3x4_r27` (rank `27`). -/
theorem ggUp_4x3x4_r27_exact :
    IsExactIntScheme ggUp_4x3x4_r27_U ggUp_4x3x4_r27_V ggUp_4x3x4_r27_W (ggUpTensor 4 3 false false false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Rectangular `⟨4,3,4 : 27⟩_gt` (`SYRK`) over `ℤ` (naive `30 -> 27`, `q_up = 8`). -/

def gt_4x3x4_r27_U (q : Fin 27) (i : Fin 12) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 4 => 1 | 6 => -1 | _ => 0
  | 1 => match i.1 with | 2 => -1 | 5 => -1 | _ => 0
  | 2 => match i.1 with | 4 => 1 | 7 => -1 | 8 => 1 | 9 => -1 | 10 => 1 | _ => 0
  | 3 => match i.1 with | 6 => 1 | 7 => -1 | 8 => 1 | _ => 0
  | 4 => if i.1 == 6 then 1 else 0
  | 5 => match i.1 with | 0 => 1 | 1 => 1 | 2 => -1 | _ => 0
  | 6 => match i.1 with | 4 => -1 | 7 => 1 | 9 => 1 | 10 => -1 | _ => 0
  | 7 => match i.1 with | 0 => -1 | 2 => 1 | _ => 0
  | 8 => match i.1 with | 0 => -1 | 1 => 1 | 3 => -1 | 4 => 1 | _ => 0
  | 9 => if i.1 == 1 then 1 else 0
  | 10 => if i.1 == 0 then -1 else 0
  | 11 => match i.1 with | 0 => 1 | 1 => 1 | 2 => -1 | _ => 0
  | 12 => match i.1 with | 4 => 1 | 7 => -1 | 8 => 1 | 10 => 1 | 11 => -1 | _ => 0
  | 13 => match i.1 with | 0 => -1 | 3 => -1 | 4 => 1 | _ => 0
  | 14 => match i.1 with | 0 => 1 | 5 => 1 | _ => 0
  | 15 => if i.1 == 5 then 1 else 0
  | 16 => match i.1 with | 6 => -1 | 7 => 1 | _ => 0
  | 17 => if i.1 == 4 then 1 else 0
  | 18 => match i.1 with | 0 => -1 | 2 => 1 | _ => 0
  | 19 => if i.1 == 0 then -1 else 0
  | 20 => match i.1 with | 4 => -1 | 7 => 1 | 8 => -1 | _ => 0
  | 21 => match i.1 with | 3 => 1 | 4 => -1 | _ => 0
  | 22 => match i.1 with | 0 => 1 | 3 => 1 | _ => 0
  | 23 => match i.1 with | 3 => 1 | 5 => -1 | 6 => -1 | _ => 0
  | 24 => match i.1 with | 1 => -1 | 2 => 1 | _ => 0
  | 25 => if i.1 == 5 then -1 else 0
  | 26 => match i.1 with | 4 => -1 | 7 => 1 | 8 => -1 | 9 => 1 | 10 => -1 | 11 => 1 | _ => 0
  | _ => 0

def gt_4x3x4_r27_V (q : Fin 27) (i : Fin 12) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 6 => -1 | 7 => -1 | 10 => 1 | _ => 0
  | 1 => if i.1 == 5 then 1 else 0
  | 2 => match i.1 with | 10 => 1 | 11 => 1 | _ => 0
  | 3 => match i.1 with | 8 => 1 | 10 => 1 | _ => 0
  | 4 => match i.1 with | 6 => -1 | 7 => -1 | 9 => 1 | 10 => 1 | _ => 0
  | 5 => match i.1 with | 8 => 1 | 10 => 1 | _ => 0
  | 6 => match i.1 with | 10 => 1 | 11 => 1 | _ => 0
  | 7 => match i.1 with | 1 => 1 | 2 => 1 | 4 => 1 | 5 => 1 | _ => 0
  | 8 => if i.1 == 4 then 1 else 0
  | 9 => match i.1 with | 4 => -1 | 7 => 1 | 8 => 1 | _ => 0
  | 10 => match i.1 with | 0 => -1 | 2 => -1 | 6 => -1 | 9 => 1 | 11 => 1 | _ => 0
  | 11 => match i.1 with | 1 => 1 | 4 => 1 | 8 => 1 | _ => 0
  | 12 => match i.1 with | 9 => 1 | 10 => 1 | _ => 0
  | 13 => match i.1 with | 4 => 1 | 6 => 1 | _ => 0
  | 14 => match i.1 with | 5 => 1 | 8 => -1 | 9 => 1 | 11 => 1 | _ => 0
  | 15 => match i.1 with | 9 => 1 | 11 => 1 | _ => 0
  | 16 => match i.1 with | 7 => 1 | 8 => 1 | _ => 0
  | 17 => match i.1 with | 6 => 1 | 7 => 1 | _ => 0
  | 18 => match i.1 with | 5 => 1 | 10 => 1 | 11 => 1 | _ => 0
  | 19 => match i.1 with | 3 => 1 | 5 => 1 | 6 => -1 | 8 => -1 | 9 => 1 | 11 => 1 | _ => 0
  | 20 => if i.1 == 10 then 1 else 0
  | 21 => if i.1 == 6 then 1 else 0
  | 22 => match i.1 with | 3 => 1 | 4 => 1 | _ => 0
  | 23 => if i.1 == 9 then 1 else 0
  | 24 => if i.1 == 8 then 1 else 0
  | 25 => match i.1 with | 8 => -1 | 9 => 1 | 11 => 1 | _ => 0
  | 26 => match i.1 with | 9 => 1 | 10 => 1 | 11 => 1 | _ => 0
  | _ => 0

def gt_4x3x4_r27_W (q : Fin 27) (i : Fin 10) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 6 => 1 | 7 => 1 | 8 => 1 | _ => 0
  | 1 => match i.1 with | 0 => 1 | 1 => -1 | 3 => 1 | _ => 0
  | 2 => match i.1 with | 8 => 1 | 9 => 1 | _ => 0
  | 3 => if i.1 == 7 then 1 else 0
  | 4 => match i.1 with | 6 => 1 | 8 => 1 | _ => 0
  | 5 => if i.1 == 3 then 1 else 0
  | 6 => if i.1 == 8 then 1 else 0
  | 7 => if i.1 == 0 then 1 else 0
  | 8 => match i.1 with | 0 => -1 | 1 => 1 | 2 => 1 | _ => 0
  | 9 => if i.1 == 2 then 1 else 0
  | 10 => if i.1 == 0 then 1 else 0
  | 11 => if i.1 == 0 then 1 else 0
  | 12 => if i.1 == 9 then 1 else 0
  | 13 => match i.1 with | 0 => 1 | 1 => -1 | 2 => -1 | 4 => 1 | _ => 0
  | 14 => match i.1 with | 0 => 1 | 1 => -1 | 3 => 1 | 4 => 1 | _ => 0
  | 15 => match i.1 with | 5 => 1 | 6 => 1 | _ => 0
  | 16 => if i.1 == 7 then 1 else 0
  | 17 => match i.1 with | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | _ => 0
  | 18 => if i.1 == 3 then 1 else 0
  | 19 => match i.1 with | 1 => -1 | 4 => 1 | _ => 0
  | 20 => match i.1 with | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 21 => match i.1 with | 0 => 1 | 1 => -1 | 2 => -1 | 4 => 1 | 5 => 1 | _ => 0
  | 22 => if i.1 == 4 then 1 else 0
  | 23 => if i.1 == 6 then 1 else 0
  | 24 => match i.1 with | 0 => 1 | 2 => 1 | 3 => 1 | _ => 0
  | 25 => match i.1 with | 0 => 1 | 1 => -1 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 0
  | 26 => if i.1 == 9 then 1 else 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `gt_4x3x4_r27` (rank `27`). -/
theorem gt_4x3x4_r27_exact :
    IsExactIntScheme gt_4x3x4_r27_U gt_4x3x4_r27_V gt_4x3x4_r27_W (gtTensor 4 3 false false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Rectangular `⟨4,5,4 : 44⟩_gg_up` over `ℤ` (naive `50 -> 44`, `q = 15`). -/

def ggUp_4x5x4_r44_U (q : Fin 44) (i : Fin 20) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 6 => 1 | 11 => -1 | 16 => 1 | 17 => -1 | _ => 0
  | 1 => match i.1 with | 0 => -1 | 1 => 1 | 5 => -1 | 6 => 1 | 7 => 1 | 8 => -1 | 12 => 1 | 13 => -1 | 15 => 1 | _ => 0
  | 2 => match i.1 with | 0 => -1 | 1 => 1 | _ => 0
  | 3 => match i.1 with | 0 => 1 | 1 => -1 | 6 => -1 | 8 => 1 | _ => 0
  | 4 => match i.1 with | 1 => -1 | 11 => 1 | _ => 0
  | 5 => match i.1 with | 1 => -1 | 4 => 1 | _ => 0
  | 6 => match i.1 with | 0 => 1 | 4 => -1 | 5 => -1 | 9 => 1 | _ => 0
  | 7 => match i.1 with | 1 => -1 | 3 => 1 | 6 => 1 | 8 => -1 | _ => 0
  | 8 => match i.1 with | 0 => 2 | 1 => -2 | 6 => -3 | 8 => 3 | 11 => 1 | 12 => -2 | 13 => 1 | 14 => -2 | _ => 0
  | 9 => if i.1 == 6 then -1 else 0
  | 10 => match i.1 with | 0 => 2 | 1 => 1 | 2 => -1 | 3 => -1 | 4 => -1 | _ => 0
  | 11 => if i.1 == 2 then 1 else 0
  | 12 => match i.1 with | 0 => 1 | 1 => -1 | 2 => -1 | 5 => 1 | 6 => 1 | 7 => -1 | 8 => 1 | 10 => -1 | 11 => -1 | 14 => 1 | 16 => 1 | 17 => -1 | 18 => 1 | 19 => -1 | _ => 0
  | 13 => match i.1 with | 0 => 1 | 4 => -1 | 6 => -1 | 8 => 1 | _ => 0
  | 14 => match i.1 with | 6 => 1 | 7 => 1 | 8 => -1 | _ => 0
  | 15 => match i.1 with | 0 => -1 | 1 => -1 | 4 => 1 | _ => 0
  | 16 => match i.1 with | 6 => 1 | 8 => -1 | _ => 0
  | 17 => match i.1 with | 1 => -1 | 2 => 1 | _ => 0
  | 18 => match i.1 with | 0 => 1 | 1 => -1 | 6 => 1 | _ => 0
  | 19 => match i.1 with | 0 => -2 | 1 => -1 | 2 => 1 | 4 => 1 | _ => 0
  | 20 => match i.1 with | 0 => -1 | 1 => 1 | 3 => -1 | 4 => 1 | _ => 0
  | 21 => match i.1 with | 0 => -1 | 1 => 1 | 5 => -1 | 6 => -1 | 7 => 1 | 8 => -1 | 10 => 1 | 11 => 1 | 12 => 1 | 14 => -1 | 16 => -1 | 17 => 1 | 18 => -1 | 19 => 1 | _ => 0
  | 22 => match i.1 with | 6 => -1 | 8 => 1 | 12 => -1 | _ => 0
  | 23 => match i.1 with | 0 => -1 | 1 => 1 | 8 => -1 | 9 => 1 | _ => 0
  | 24 => match i.1 with | 2 => -1 | 6 => -1 | 8 => 1 | _ => 0
  | 25 => match i.1 with | 2 => -1 | 7 => 1 | _ => 0
  | 26 => match i.1 with | 0 => 1 | 1 => -1 | 11 => 1 | _ => 0
  | 27 => match i.1 with | 1 => -1 | 4 => 1 | 6 => 1 | 9 => -1 | _ => 0
  | 28 => match i.1 with | 0 => -1 | 3 => -1 | 4 => 1 | 11 => 1 | _ => 0
  | 29 => match i.1 with | 11 => -1 | 12 => -1 | 13 => 1 | _ => 0
  | 30 => match i.1 with | 0 => -1 | 1 => 1 | 10 => 1 | 12 => 1 | 13 => -1 | _ => 0
  | 31 => match i.1 with | 2 => -1 | 6 => 1 | _ => 0
  | 32 => if i.1 == 17 then 1 else 0
  | 33 => match i.1 with | 0 => 1 | 1 => -1 | 5 => 1 | 7 => -1 | 8 => 1 | 15 => -1 | 17 => -1 | 18 => 1 | _ => 0
  | 34 => match i.1 with | 0 => 1 | 1 => 1 | 2 => -1 | 4 => -1 | _ => 0
  | 35 => match i.1 with | 0 => 1 | 1 => -1 | 5 => 1 | 6 => -1 | 7 => -1 | 8 => 1 | 10 => -1 | 12 => -1 | 13 => 1 | _ => 0
  | 36 => match i.1 with | 1 => 1 | 3 => 1 | 4 => -1 | 6 => -2 | 7 => 1 | 9 => -1 | 16 => -1 | 17 => 1 | 18 => -1 | 19 => 1 | _ => 0
  | 37 => match i.1 with | 0 => -1 | 1 => 1 | 5 => -1 | 6 => 1 | 8 => -1 | 9 => 1 | 10 => 1 | 12 => 1 | 13 => -1 | _ => 0
  | 38 => match i.1 with | 0 => 1 | 3 => 1 | 4 => -1 | 6 => -1 | _ => 0
  | 39 => match i.1 with | 0 => -1 | 1 => 1 | 6 => 2 | 8 => -2 | 11 => -1 | 12 => 1 | 14 => 1 | _ => 0
  | 40 => match i.1 with | 5 => 1 | 6 => -1 | 8 => 1 | 9 => -1 | _ => 0
  | 41 => match i.1 with | 0 => -1 | 1 => 1 | 5 => 1 | 6 => -2 | 7 => 1 | _ => 0
  | 42 => match i.1 with | 0 => -1 | 1 => -1 | 2 => 1 | 3 => 1 | _ => 0
  | 43 => match i.1 with | 1 => 1 | 2 => -1 | 3 => 1 | 11 => -2 | _ => 0
  | _ => 0

def ggUp_4x5x4_r44_V (q : Fin 44) (i : Fin 20) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 7 => 1 | 19 => 1 | _ => 0
  | 1 => match i.1 with | 3 => 1 | 15 => 1 | 19 => 1 | _ => 0
  | 2 => match i.1 with | 1 => -1 | 2 => 1 | 6 => 1 | 7 => -1 | 13 => 1 | 14 => 1 | 15 => -1 | 18 => 1 | _ => 0
  | 3 => match i.1 with | 1 => -1 | 2 => 1 | 13 => 1 | 18 => 1 | _ => 0
  | 4 => match i.1 with | 3 => -1 | 7 => -1 | 15 => 1 | _ => 0
  | 5 => match i.1 with | 13 => 1 | 17 => 1 | _ => 0
  | 6 => match i.1 with | 1 => -1 | 2 => 1 | 9 => 1 | _ => 0
  | 7 => match i.1 with | 13 => -1 | 14 => 1 | _ => 0
  | 8 => match i.1 with | 2 => 1 | 14 => 1 | 19 => 1 | _ => 0
  | 9 => match i.1 with | 1 => -1 | 2 => 1 | 5 => -1 | 6 => 1 | 7 => -1 | 9 => -1 | 13 => -1 | 14 => 1 | 15 => -1 | 17 => -1 | 18 => 1 | _ => 0
  | 10 => match i.1 with | 4 => -1 | 6 => 1 | 12 => -1 | 14 => 1 | 16 => -1 | 18 => 1 | _ => 0
  | 11 => match i.1 with | 1 => -1 | 2 => 1 | 5 => -1 | 6 => 1 | 9 => -1 | 11 => 1 | 13 => -1 | 14 => 1 | 15 => 1 | 17 => -1 | 18 => 1 | 19 => 1 | _ => 0
  | 12 => match i.1 with | 11 => 1 | 15 => 1 | 19 => 1 | _ => 0
  | 13 => match i.1 with | 13 => 1 | 18 => 1 | _ => 0
  | 14 => match i.1 with | 3 => 1 | 10 => -1 | 11 => 1 | 19 => 1 | _ => 0
  | 15 => match i.1 with | 4 => -1 | 6 => 1 | 8 => -1 | 10 => 1 | _ => 0
  | 16 => match i.1 with | 1 => -1 | 2 => 1 | 10 => -1 | 11 => 1 | 13 => 1 | 14 => -1 | 15 => 1 | 19 => 1 | _ => 0
  | 17 => match i.1 with | 1 => -1 | 2 => 1 | 5 => -1 | 6 => 1 | 13 => -1 | 14 => 1 | 17 => -1 | 18 => 1 | _ => 0
  | 18 => match i.1 with | 2 => 1 | 6 => 1 | 7 => -1 | 14 => 1 | 15 => -1 | 18 => 1 | _ => 0
  | 19 => match i.1 with | 0 => -1 | 2 => 1 | 12 => -1 | 14 => 1 | 16 => -1 | 18 => 1 | _ => 0
  | 20 => match i.1 with | 2 => 1 | 6 => 1 | 13 => -1 | 14 => 1 | 18 => 1 | _ => 0
  | 21 => match i.1 with | 11 => 1 | 15 => 1 | _ => 0
  | 22 => match i.1 with | 2 => 1 | 10 => -1 | 11 => 1 | 15 => 1 | 18 => 1 | _ => 0
  | 23 => match i.1 with | 2 => 1 | 18 => 1 | _ => 0
  | 24 => match i.1 with | 10 => -1 | 11 => 1 | 15 => 1 | 19 => 1 | _ => 0
  | 25 => if i.1 == 10 then 1 else 0
  | 26 => match i.1 with | 2 => -1 | 3 => 1 | 6 => -1 | 7 => 1 | 14 => -1 | 15 => 1 | 18 => -1 | 19 => 1 | _ => 0
  | 27 => match i.1 with | 1 => -1 | 2 => 1 | 9 => 1 | 17 => -1 | 18 => 1 | _ => 0
  | 28 => match i.1 with | 2 => 1 | 6 => 1 | 14 => 1 | 18 => 1 | 19 => 1 | _ => 0
  | 29 => match i.1 with | 3 => 1 | 15 => 1 | 19 => 1 | _ => 0
  | 30 => match i.1 with | 2 => -1 | 3 => 1 | _ => 0
  | 31 => match i.1 with | 1 => -1 | 2 => 1 | 5 => -1 | 6 => 1 | 9 => -1 | 13 => -1 | 14 => 1 | 17 => -1 | 18 => 1 | _ => 0
  | 32 => match i.1 with | 7 => 1 | 11 => 1 | 15 => 1 | 19 => 1 | _ => 0
  | 33 => match i.1 with | 15 => 1 | 19 => 1 | _ => 0
  | 34 => match i.1 with | 0 => -1 | 2 => 1 | 8 => -1 | 10 => 1 | 16 => -1 | 18 => 1 | _ => 0
  | 35 => match i.1 with | 3 => 1 | 19 => 1 | _ => 0
  | 36 => if i.1 == 19 then 1 else 0
  | 37 => match i.1 with | 2 => 1 | 19 => 1 | _ => 0
  | 38 => match i.1 with | 2 => 1 | 6 => 1 | 14 => 1 | 18 => 1 | _ => 0
  | 39 => match i.1 with | 2 => 2 | 14 => 2 | 18 => 1 | 19 => 1 | _ => 0
  | 40 => if i.1 == 2 then 1 else 0
  | 41 => if i.1 == 9 then 1 else 0
  | 42 => match i.1 with | 4 => -1 | 6 => 1 | 16 => -1 | 18 => 1 | _ => 0
  | 43 => match i.1 with | 15 => 1 | 19 => 1 | _ => 0
  | _ => 0

def ggUp_4x5x4_r44_W (q : Fin 44) (i : Fin 10) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 9 then 1 else 0
  | 1 => if i.1 == 9 then 1 else 0
  | 2 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 4 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | 3 => match i.1 with | 0 => 1 | 2 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | 4 => if i.1 == 3 then 1 else 0
  | 5 => match i.1 with | 1 => 1 | 4 => 1 | _ => 0
  | 6 => if i.1 == 4 then 1 else 0
  | 7 => match i.1 with | 0 => 1 | 2 => 1 | _ => 0
  | 8 => if i.1 == 7 then 1 else 0
  | 9 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | _ => 0
  | 10 => if i.1 == 0 then 1 else 0
  | 11 => match i.1 with | 0 => 1 | 2 => 1 | 3 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | _ => 0
  | 12 => match i.1 with | 7 => 1 | 8 => 1 | _ => 0
  | 13 => match i.1 with | 0 => -1 | 2 => -1 | 4 => 1 | _ => 0
  | 14 => if i.1 == 6 then 1 else 0
  | 15 => if i.1 == 0 then 1 else 0
  | 16 => match i.1 with | 0 => 1 | 2 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | 17 => if i.1 == 1 then 1 else 0
  | 18 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 19 => if i.1 == 0 then 1 else 0
  | 20 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0
  | 21 => match i.1 with | 7 => 1 | 8 => 1 | _ => 0
  | 22 => if i.1 == 7 then 1 else 0
  | 23 => match i.1 with | 4 => 1 | 5 => 1 | _ => 0
  | 24 => match i.1 with | 0 => 1 | 2 => 1 | 5 => 1 | 6 => 1 | _ => 0
  | 25 => match i.1 with | 5 => 1 | 6 => 1 | _ => 0
  | 26 => match i.1 with | 3 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 27 => if i.1 == 4 then 1 else 0
  | 28 => match i.1 with | 3 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 29 => match i.1 with | 8 => 1 | 9 => 1 | _ => 0
  | 30 => match i.1 with | 6 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 31 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | _ => 0
  | 32 => if i.1 == 9 then 1 else 0
  | 33 => if i.1 == 9 then 1 else 0
  | 34 => if i.1 == 0 then 1 else 0
  | 35 => match i.1 with | 6 => 1 | 9 => 1 | _ => 0
  | 36 => match i.1 with | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 37 => match i.1 with | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 38 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 39 => if i.1 == 7 then 1 else 0
  | 40 => match i.1 with | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 41 => if i.1 == 4 then 1 else 0
  | 42 => if i.1 == 0 then 1 else 0
  | 43 => if i.1 == 3 then 1 else 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `ggUp_4x5x4_r44` (rank `44`). -/
theorem ggUp_4x5x4_r44_exact :
    IsExactIntScheme ggUp_4x5x4_r44_U ggUp_4x5x4_r44_V ggUp_4x5x4_r44_W (ggUpTensor 4 5 false false false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Rectangular `⟨4,5,4 : 44⟩_gt` (`SYRK`) over `ℤ` (naive `50 -> 44`, `q_up = 13`). -/

def gt_4x5x4_r44_U (q : Fin 44) (i : Fin 20) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 1 => 1 | 3 => -1 | _ => 0
  | 1 => match i.1 with | 12 => 1 | 14 => -1 | _ => 0
  | 2 => match i.1 with | 0 => -1 | 2 => -1 | 4 => 1 | 5 => -2 | 15 => 1 | 17 => 1 | 19 => -1 | _ => 0
  | 3 => match i.1 with | 4 => -1 | 9 => -1 | _ => 0
  | 4 => match i.1 with | 2 => -1 | 3 => -1 | 4 => 1 | _ => 0
  | 5 => match i.1 with | 0 => 1 | 2 => -1 | 3 => -1 | 4 => 2 | _ => 0
  | 6 => match i.1 with | 1 => -1 | 2 => 1 | _ => 0
  | 7 => match i.1 with | 0 => -1 | 1 => 1 | 2 => -2 | 5 => -1 | 6 => 1 | 7 => -2 | _ => 0
  | 8 => match i.1 with | 12 => -1 | 13 => 1 | 14 => 1 | _ => 0
  | 9 => match i.1 with | 1 => -1 | 2 => 1 | 6 => -1 | 7 => 1 | 16 => 1 | 17 => -1 | _ => 0
  | 10 => match i.1 with | 6 => 1 | 8 => -1 | 9 => -1 | 10 => -1 | 12 => 1 | _ => 0
  | 11 => match i.1 with | 1 => 1 | 3 => -1 | 9 => 1 | _ => 0
  | 12 => if i.1 == 9 then 1 else 0
  | 13 => match i.1 with | 3 => -1 | 4 => 1 | _ => 0
  | 14 => match i.1 with | 2 => 1 | 9 => 1 | _ => 0
  | 15 => match i.1 with | 0 => 1 | 1 => -1 | 7 => 1 | 8 => -1 | 9 => -1 | _ => 0
  | 16 => match i.1 with | 0 => 1 | 1 => -1 | 2 => 1 | 5 => 1 | 6 => -1 | 7 => 1 | _ => 0
  | 17 => match i.1 with | 9 => -1 | 12 => 1 | 13 => -1 | _ => 0
  | 18 => if i.1 == 2 then 1 else 0
  | 19 => match i.1 with | 7 => -1 | 8 => 1 | 9 => 1 | _ => 0
  | 20 => match i.1 with | 7 => 1 | 9 => -1 | _ => 0
  | 21 => if i.1 == 3 then 1 else 0
  | 22 => match i.1 with | 1 => -1 | 3 => 1 | 6 => -1 | 8 => 1 | _ => 0
  | 23 => match i.1 with | 6 => 1 | 8 => -1 | 9 => -1 | 11 => -1 | 13 => 1 | 14 => 1 | _ => 0
  | 24 => match i.1 with | 9 => -1 | 14 => 1 | _ => 0
  | 25 => match i.1 with | 0 => -1 | 1 => 1 | 2 => -1 | _ => 0
  | 26 => match i.1 with | 5 => -1 | 7 => 1 | 10 => 1 | 12 => -1 | _ => 0
  | 27 => match i.1 with | 1 => 1 | 2 => -1 | 3 => -1 | _ => 0
  | 28 => match i.1 with | 2 => 1 | 3 => -1 | 4 => -1 | 7 => 1 | 8 => -1 | 9 => -1 | _ => 0
  | 29 => match i.1 with | 0 => -1 | 3 => 1 | 5 => -2 | 7 => -1 | 8 => 1 | 9 => 1 | 15 => 1 | 18 => -1 | _ => 0
  | 30 => match i.1 with | 0 => -1 | 2 => 1 | 3 => 2 | 4 => -2 | _ => 0
  | 31 => match i.1 with | 1 => 1 | 2 => -1 | 3 => -1 | 6 => 1 | 8 => -1 | 9 => -1 | 16 => -1 | 17 => 1 | 18 => 1 | _ => 0
  | 32 => match i.1 with | 11 => 1 | 12 => -1 | _ => 0
  | 33 => match i.1 with | 0 => -1 | 1 => 1 | 2 => -1 | 5 => -1 | _ => 0
  | 34 => match i.1 with | 0 => 1 | 4 => -1 | 5 => 2 | 9 => -1 | 15 => -1 | 19 => 1 | _ => 0
  | 35 => match i.1 with | 0 => 1 | 1 => -1 | 2 => 1 | 3 => 1 | 4 => -1 | _ => 0
  | 36 => if i.1 == 5 then 1 else 0
  | 37 => match i.1 with | 6 => 1 | 7 => -1 | 11 => -1 | 12 => 1 | _ => 0
  | 38 => match i.1 with | 5 => -1 | 9 => 1 | 10 => 1 | 12 => -1 | _ => 0
  | 39 => match i.1 with | 2 => -1 | 3 => -1 | 4 => 1 | _ => 0
  | 40 => match i.1 with | 0 => 1 | 5 => 1 | _ => 0
  | 41 => match i.1 with | 0 => -1 | 1 => 1 | 3 => -1 | _ => 0
  | 42 => match i.1 with | 5 => -1 | 9 => 1 | 10 => 1 | 14 => -1 | _ => 0
  | 43 => match i.1 with | 6 => 1 | 8 => -1 | 9 => -1 | 11 => -1 | 12 => 1 | _ => 0
  | _ => 0

def gt_4x5x4_r44_V (q : Fin 44) (i : Fin 20) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 10 => -1 | 11 => -1 | 12 => -1 | 14 => -1 | 15 => 1 | _ => 0
  | 1 => match i.1 with | 10 => -1 | 11 => -1 | 12 => -1 | 13 => -1 | 15 => 1 | 16 => 1 | 17 => 1 | 18 => 1 | _ => 0
  | 2 => match i.1 with | 16 => 1 | 17 => 1 | _ => 0
  | 3 => match i.1 with | 8 => 1 | 9 => -1 | 10 => -1 | 11 => -1 | 13 => -1 | 14 => 1 | 15 => 1 | 16 => 1 | _ => 0
  | 4 => match i.1 with | 0 => -1 | 1 => -1 | 2 => -1 | 15 => 1 | _ => 0
  | 5 => match i.1 with | 1 => 1 | 3 => 1 | 4 => 1 | 12 => 1 | 14 => 1 | _ => 0
  | 6 => match i.1 with | 5 => -1 | 6 => -1 | 12 => 1 | 14 => 1 | 16 => 1 | _ => 0
  | 7 => match i.1 with | 6 => -1 | 7 => -1 | 8 => -1 | 11 => 1 | 12 => 1 | 13 => 1 | _ => 0
  | 8 => match i.1 with | 15 => 1 | 16 => 1 | 17 => 1 | 18 => 1 | 19 => 1 | _ => 0
  | 9 => match i.1 with | 15 => 1 | 16 => 1 | 18 => 1 | 19 => 1 | _ => 0
  | 10 => match i.1 with | 10 => -1 | 15 => 1 | _ => 0
  | 11 => match i.1 with | 12 => 1 | 14 => 1 | 16 => 1 | _ => 0
  | 12 => match i.1 with | 16 => 1 | 17 => 1 | 19 => 1 | _ => 0
  | 13 => match i.1 with | 0 => -1 | 1 => 1 | 2 => 1 | 4 => 1 | 15 => 1 | _ => 0
  | 14 => match i.1 with | 8 => 1 | 9 => -1 | 10 => -1 | 11 => -1 | 12 => -1 | 13 => -1 | 15 => 1 | 16 => 1 | 17 => 1 | 19 => 1 | _ => 0
  | 15 => match i.1 with | 8 => -1 | 10 => 1 | 15 => -1 | 18 => 1 | _ => 0
  | 16 => match i.1 with | 6 => -2 | 7 => -1 | 8 => -1 | 10 => -1 | 11 => 1 | 12 => 1 | 13 => 1 | 15 => 1 | 16 => 1 | _ => 0
  | 17 => match i.1 with | 15 => 1 | 16 => 1 | 17 => 1 | 19 => 1 | _ => 0
  | 18 => match i.1 with | 6 => -1 | 7 => -1 | 8 => -1 | 9 => -1 | 16 => 1 | 17 => 1 | 18 => 1 | 19 => 1 | _ => 0
  | 19 => match i.1 with | 11 => -1 | 13 => -1 | 16 => 1 | 18 => 1 | _ => 0
  | 20 => match i.1 with | 16 => 1 | 17 => 1 | 18 => 1 | _ => 0
  | 21 => match i.1 with | 8 => 1 | 9 => -1 | 10 => -1 | 11 => -1 | 12 => 1 | 13 => -1 | 14 => 2 | 15 => 1 | 16 => 2 | 18 => 1 | 19 => 1 | _ => 0
  | 22 => match i.1 with | 10 => -1 | 11 => -1 | 15 => 1 | 16 => 1 | _ => 0
  | 23 => if i.1 == 13 then 1 else 0
  | 24 => match i.1 with | 10 => 1 | 11 => 1 | 12 => 1 | 14 => 1 | _ => 0
  | 25 => match i.1 with | 5 => 1 | 8 => -1 | 18 => 1 | _ => 0
  | 26 => match i.1 with | 11 => 1 | 12 => 1 | 13 => 1 | _ => 0
  | 27 => match i.1 with | 1 => 1 | 12 => 1 | 14 => 1 | _ => 0
  | 28 => match i.1 with | 8 => 1 | 10 => -1 | 11 => -1 | 13 => -1 | 15 => 1 | 16 => 1 | _ => 0
  | 29 => match i.1 with | 15 => 1 | 19 => 1 | _ => 0
  | 30 => match i.1 with | 0 => -1 | 1 => 1 | 3 => 1 | 4 => 1 | 12 => 1 | 14 => 1 | 15 => 1 | _ => 0
  | 31 => match i.1 with | 15 => 1 | 18 => 1 | 19 => 1 | _ => 0
  | 32 => if i.1 == 16 then 1 else 0
  | 33 => match i.1 with | 5 => -1 | 6 => -1 | 16 => 1 | _ => 0
  | 34 => match i.1 with | 16 => 1 | 17 => 1 | 19 => 1 | _ => 0
  | 35 => match i.1 with | 9 => -1 | 19 => 1 | _ => 0
  | 36 => if i.1 == 15 then 1 else 0
  | 37 => match i.1 with | 11 => 1 | 13 => 1 | _ => 0
  | 38 => match i.1 with | 10 => -1 | 11 => -1 | 12 => -1 | 13 => -1 | 15 => 1 | _ => 0
  | 39 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 8 => 1 | 9 => -1 | 10 => -1 | 11 => -1 | 13 => -1 | 14 => 1 | 16 => 1 | 19 => 1 | _ => 0
  | 40 => match i.1 with | 5 => -1 | 6 => -1 | 15 => 1 | 16 => 1 | _ => 0
  | 41 => match i.1 with | 8 => -1 | 9 => -1 | 18 => 1 | 19 => 1 | _ => 0
  | 42 => match i.1 with | 10 => 1 | 11 => 1 | 12 => 1 | 13 => 1 | _ => 0
  | 43 => match i.1 with | 11 => -1 | 13 => -1 | 16 => 1 | _ => 0
  | _ => 0

def gt_4x5x4_r44_W (q : Fin 44) (i : Fin 10) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 2 => -1 | 5 => 1 | 7 => 1 | _ => 0
  | 1 => if i.1 == 8 then 1 else 0
  | 2 => if i.1 == 9 then 1 else 0
  | 3 => match i.1 with | 1 => 1 | 3 => 1 | 9 => 1 | _ => 0
  | 4 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 9 => 1 | _ => 0
  | 5 => if i.1 == 0 then 1 else 0
  | 6 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 9 => 1 | _ => 0
  | 7 => if i.1 == 4 then 1 else 0
  | 8 => if i.1 == 8 then 1 else 0
  | 9 => if i.1 == 9 then 1 else 0
  | 10 => match i.1 with | 4 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | 11 => match i.1 with | 1 => 1 | 3 => 1 | 5 => 1 | 7 => 1 | 9 => 1 | _ => 0
  | 12 => match i.1 with | 1 => -1 | 3 => -1 | 4 => 1 | 6 => 1 | 8 => 1 | _ => 0
  | 13 => if i.1 == 0 then 1 else 0
  | 14 => match i.1 with | 1 => 1 | 3 => 1 | 4 => -1 | 9 => 1 | _ => 0
  | 15 => match i.1 with | 2 => 1 | 4 => 1 | _ => 0
  | 16 => if i.1 == 4 then 1 else 0
  | 17 => if i.1 == 8 then 1 else 0
  | 18 => match i.1 with | 1 => -1 | 4 => 1 | _ => 0
  | 19 => match i.1 with | 2 => 1 | 4 => 1 | 6 => 1 | 9 => 1 | _ => 0
  | 20 => if i.1 == 6 then 1 else 0
  | 21 => match i.1 with | 1 => 1 | 2 => 1 | 3 => 1 | 9 => 1 | _ => 0
  | 22 => match i.1 with | 5 => 1 | 7 => 1 | _ => 0
  | 23 => if i.1 == 7 then 1 else 0
  | 24 => if i.1 == 7 then 1 else 0
  | 25 => match i.1 with | 1 => -1 | 4 => 1 | _ => 0
  | 26 => match i.1 with | 4 => 1 | 5 => 1 | _ => 0
  | 27 => if i.1 == 0 then 1 else 0
  | 28 => if i.1 == 2 then 1 else 0
  | 29 => if i.1 == 9 then 1 else 0
  | 30 => if i.1 == 0 then 1 else 0
  | 31 => if i.1 == 9 then 1 else 0
  | 32 => match i.1 with | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 33 => match i.1 with | 0 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 9 => 1 | _ => 0
  | 34 => if i.1 == 9 then 1 else 0
  | 35 => match i.1 with | 1 => 1 | 2 => 1 | _ => 0
  | 36 => match i.1 with | 0 => -1 | 2 => -1 | 3 => -1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0
  | 37 => match i.1 with | 4 => 1 | 5 => 1 | 6 => 1 | 9 => 1 | _ => 0
  | 38 => match i.1 with | 4 => 1 | 5 => 1 | 7 => 1 | 8 => 1 | _ => 0
  | 39 => match i.1 with | 1 => 1 | 2 => 1 | 3 => 1 | 9 => 1 | _ => 0
  | 40 => match i.1 with | 0 => 1 | 2 => 1 | 3 => 1 | 9 => 1 | _ => 0
  | 41 => match i.1 with | 1 => 1 | 2 => 1 | _ => 0
  | 42 => match i.1 with | 7 => 1 | 8 => 1 | _ => 0
  | 43 => match i.1 with | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 9 => 1 | _ => 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `gt_4x5x4_r44` (rank `44`). -/
theorem gt_4x5x4_r44_exact :
    IsExactIntScheme gt_4x5x4_r44_U gt_4x5x4_r44_V gt_4x5x4_r44_W (gtTensor 4 5 false false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Rectangular `⟨5,3,5 : 38⟩_gg_up` over `ℤ` (naive `45 -> 38`, `q = 7`). -/

def ggUp_5x3x5_r38_U (q : Fin 38) (i : Fin 15) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 0 => -1 | 3 => -1 | 4 => 1 | 6 => 1 | 13 => 1 | _ => 0
  | 1 => match i.1 with | 2 => 1 | 5 => 1 | 8 => -1 | 10 => 1 | _ => 0
  | 2 => match i.1 with | 0 => 1 | 2 => 1 | 3 => 1 | 4 => -1 | 5 => 1 | 6 => -1 | 8 => -1 | 13 => -1 | 14 => 1 | _ => 0
  | 3 => match i.1 with | 2 => 1 | 5 => 1 | _ => 0
  | 4 => match i.1 with | 2 => -1 | 4 => 1 | 5 => -1 | 8 => 1 | _ => 0
  | 5 => match i.1 with | 2 => 1 | 4 => 1 | 8 => -1 | 11 => 1 | _ => 0
  | 6 => if i.1 == 1 then 1 else 0
  | 7 => match i.1 with | 2 => -1 | 5 => -1 | 8 => 1 | _ => 0
  | 8 => match i.1 with | 0 => -1 | 1 => 1 | 3 => -1 | 6 => 1 | _ => 0
  | 9 => match i.1 with | 1 => 1 | 2 => -1 | 4 => 1 | 5 => -1 | _ => 0
  | 10 => match i.1 with | 2 => 1 | 3 => 1 | _ => 0
  | 11 => if i.1 == 2 then -1 else 0
  | 12 => match i.1 with | 1 => -1 | 4 => -1 | 7 => 1 | 10 => -1 | _ => 0
  | 13 => match i.1 with | 0 => -1 | 1 => 1 | 3 => -1 | 4 => 1 | 6 => 1 | 7 => -1 | 10 => 1 | _ => 0
  | 14 => match i.1 with | 0 => 1 | 1 => -1 | 4 => -1 | 6 => -1 | 7 => 1 | 9 => 1 | 10 => -1 | _ => 0
  | 15 => match i.1 with | 0 => -1 | 3 => -1 | 6 => 1 | 12 => 1 | _ => 0
  | 16 => match i.1 with | 2 => 1 | 3 => -1 | 5 => 1 | 8 => -1 | 11 => 1 | _ => 0
  | 17 => match i.1 with | 0 => 1 | 1 => 1 | _ => 0
  | 18 => match i.1 with | 0 => 1 | 3 => 1 | _ => 0
  | 19 => match i.1 with | 0 => 1 | 1 => -1 | 3 => 1 | 6 => -1 | 7 => 1 | _ => 0
  | 20 => match i.1 with | 3 => -1 | 4 => -1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => -1 | _ => 0
  | 21 => match i.1 with | 2 => -1 | 3 => -1 | 8 => 1 | _ => 0
  | 22 => match i.1 with | 2 => -1 | 4 => 1 | 5 => -1 | 7 => -1 | 8 => 1 | _ => 0
  | 23 => match i.1 with | 4 => 1 | 7 => -1 | _ => 0
  | 24 => if i.1 == 1 then -1 else 0
  | 25 => match i.1 with | 0 => 1 | 1 => -1 | 2 => -1 | _ => 0
  | 26 => if i.1 == 3 then -1 else 0
  | 27 => match i.1 with | 3 => 1 | 6 => -1 | _ => 0
  | 28 => match i.1 with | 4 => -1 | 5 => 1 | _ => 0
  | 29 => if i.1 == 4 then 1 else 0
  | 30 => if i.1 == 4 then -1 else 0
  | 31 => if i.1 == 3 then 1 else 0
  | 32 => match i.1 with | 0 => 1 | 3 => 1 | 6 => -1 | _ => 0
  | 33 => match i.1 with | 2 => 1 | 5 => 1 | 8 => -1 | 11 => 1 | _ => 0
  | 34 => if i.1 == 6 then 1 else 0
  | 35 => match i.1 with | 2 => -1 | 5 => -1 | 8 => 1 | 9 => 1 | 11 => -1 | _ => 0
  | 36 => match i.1 with | 2 => -1 | 4 => 1 | 5 => -1 | _ => 0
  | 37 => match i.1 with | 0 => -1 | 2 => -1 | _ => 0
  | _ => 0

def ggUp_5x3x5_r38_V (q : Fin 38) (i : Fin 15) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 9 => 1 | 14 => 1 | _ => 0
  | 1 => if i.1 == 8 then 1 else 0
  | 2 => if i.1 == 14 then 1 else 0
  | 3 => match i.1 with | 6 => 1 | 11 => 1 | _ => 0
  | 4 => match i.1 with | 8 => -1 | 13 => -1 | 14 => 1 | _ => 0
  | 5 => match i.1 with | 13 => -1 | 14 => 1 | _ => 0
  | 6 => match i.1 with | 2 => 1 | 7 => 1 | _ => 0
  | 7 => match i.1 with | 8 => 1 | 13 => 1 | _ => 0
  | 8 => match i.1 with | 2 => 1 | 9 => 1 | _ => 0
  | 9 => if i.1 == 6 then 1 else 0
  | 10 => match i.1 with | 2 => 1 | 14 => 1 | _ => 0
  | 11 => match i.1 with | 2 => 1 | 12 => 1 | _ => 0
  | 12 => match i.1 with | 3 => -1 | 4 => 1 | 8 => -1 | 9 => 1 | _ => 0
  | 13 => match i.1 with | 3 => -1 | 4 => 1 | 9 => 1 | _ => 0
  | 14 => match i.1 with | 3 => -1 | 4 => 1 | _ => 0
  | 15 => if i.1 == 4 then 1 else 0
  | 16 => match i.1 with | 3 => 1 | 14 => 1 | _ => 0
  | 17 => match i.1 with | 0 => 1 | 1 => 1 | 10 => -1 | 12 => -1 | 14 => 1 | _ => 0
  | 18 => if i.1 == 1 then 1 else 0
  | 19 => if i.1 == 9 then 1 else 0
  | 20 => match i.1 with | 12 => -1 | 13 => -1 | 14 => 1 | _ => 0
  | 21 => if i.1 == 14 then 1 else 0
  | 22 => match i.1 with | 8 => -1 | 12 => -1 | 13 => -1 | 14 => 1 | _ => 0
  | 23 => match i.1 with | 7 => -1 | 8 => -1 | 9 => 1 | 12 => -1 | 13 => -1 | 14 => 1 | _ => 0
  | 24 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | 5 => -1 | 7 => 1 | 10 => -1 | 12 => -1 | 14 => 1 | _ => 0
  | 25 => if i.1 == 2 then 1 else 0
  | 26 => match i.1 with | 1 => -1 | 2 => 1 | 14 => 1 | _ => 0
  | 27 => match i.1 with | 2 => -1 | 3 => -1 | 4 => 1 | 12 => -1 | 13 => -1 | 14 => 1 | _ => 0
  | 28 => match i.1 with | 11 => 1 | 12 => -1 | 14 => 1 | _ => 0
  | 29 => match i.1 with | 6 => 1 | 7 => -1 | 8 => 1 | 11 => 1 | 12 => -1 | 13 => 1 | _ => 0
  | 30 => match i.1 with | 6 => 1 | 7 => -1 | 9 => 1 | 11 => 1 | 12 => -1 | 14 => 1 | _ => 0
  | 31 => match i.1 with | 4 => 1 | 14 => 1 | _ => 0
  | 32 => match i.1 with | 4 => 1 | 9 => 1 | _ => 0
  | 33 => match i.1 with | 3 => 1 | 13 => 1 | _ => 0
  | 34 => match i.1 with | 2 => -1 | 4 => 1 | _ => 0
  | 35 => if i.1 == 3 then 1 else 0
  | 36 => match i.1 with | 6 => 1 | 11 => 1 | 12 => -1 | 14 => 1 | _ => 0
  | 37 => match i.1 with | 10 => -1 | 12 => -1 | 14 => 1 | _ => 0
  | _ => 0

def ggUp_5x3x5_r38_W (q : Fin 38) (i : Fin 15) : ℤ :=
  match q.1 with
  | 0 => if i.1 == 14 then 1 else 0
  | 1 => match i.1 with | 3 => -1 | 12 => 1 | _ => 0
  | 2 => if i.1 == 14 then 1 else 0
  | 3 => match i.1 with | 5 => 1 | 6 => 1 | 9 => 1 | _ => 0
  | 4 => match i.1 with | 6 => -1 | 7 => -1 | 8 => -1 | 10 => -1 | 13 => 1 | 14 => 1 | _ => 0
  | 5 => match i.1 with | 7 => 1 | 10 => 1 | _ => 0
  | 6 => match i.1 with | 0 => 1 | 2 => 1 | _ => 0
  | 7 => match i.1 with | 6 => -1 | 7 => -1 | 8 => -1 | 9 => -1 | 12 => 1 | 13 => 1 | 14 => 1 | _ => 0
  | 8 => match i.1 with | 4 => 1 | 9 => 1 | 11 => 1 | _ => 0
  | 9 => if i.1 == 1 then 1 else 0
  | 10 => match i.1 with | 0 => 1 | 1 => -1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 9 => 1 | 10 => 1 | 11 => 1 | _ => 0
  | 11 => match i.1 with | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1 | 5 => 1 | 6 => 1 | 10 => 1 | _ => 0
  | 12 => if i.1 == 3 then 1 else 0
  | 13 => match i.1 with | 3 => 1 | 13 => 1 | _ => 0
  | 14 => if i.1 == 13 then 1 else 0
  | 15 => if i.1 == 14 then 1 else 0
  | 16 => match i.1 with | 7 => -1 | 10 => -1 | 13 => 1 | _ => 0
  | 17 => if i.1 == 0 then 1 else 0
  | 18 => match i.1 with | 0 => -1 | 1 => 1 | _ => 0
  | 19 => match i.1 with | 9 => 1 | 11 => 1 | 13 => 1 | _ => 0
  | 20 => match i.1 with | 3 => 1 | 10 => 1 | _ => 0
  | 21 => match i.1 with | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 1 | _ => 0
  | 22 => match i.1 with | 3 => 1 | 9 => -1 | 10 => 1 | _ => 0
  | 23 => if i.1 == 9 then 1 else 0
  | 24 => if i.1 == 0 then 1 else 0
  | 25 => match i.1 with | 2 => 1 | 4 => 1 | 9 => 1 | 11 => 1 | _ => 0
  | 26 => match i.1 with | 0 => 1 | 1 => -1 | 5 => 1 | _ => 0
  | 27 => match i.1 with | 3 => 1 | 10 => 1 | _ => 0
  | 28 => match i.1 with | 1 => -1 | 5 => 1 | _ => 0
  | 29 => match i.1 with | 6 => -1 | 8 => -1 | 13 => 1 | 14 => 1 | _ => 0
  | 30 => match i.1 with | 8 => -1 | 9 => 1 | 13 => 1 | 14 => 1 | _ => 0
  | 31 => match i.1 with | 3 => -1 | 4 => -1 | 8 => 1 | 10 => -1 | 13 => 1 | _ => 0
  | 32 => match i.1 with | 3 => 1 | 4 => 1 | 14 => 1 | _ => 0
  | 33 => match i.1 with | 7 => 1 | 10 => 1 | 12 => 1 | _ => 0
  | 34 => match i.1 with | 3 => 1 | 4 => 1 | 10 => 1 | 11 => 1 | _ => 0
  | 35 => match i.1 with | 12 => 1 | 13 => 1 | _ => 0
  | 36 => match i.1 with | 1 => -1 | 5 => 1 | 6 => 1 | 9 => 1 | _ => 0
  | 37 => if i.1 == 0 then 1 else 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `ggUp_5x3x5_r38` (rank `38`). -/
theorem ggUp_5x3x5_r38_exact :
    IsExactIntScheme ggUp_5x3x5_r38_U ggUp_5x3x5_r38_V ggUp_5x3x5_r38_W (ggUpTensor 5 3 false false false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Rectangular `⟨5,3,5 : 38⟩_gt` (`SYRK`) over `ℤ` (naive `45 -> 38`, `q_up = 8`). -/

def gt_5x3x5_r38_U (q : Fin 38) (i : Fin 15) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 3 => -1 | 4 => 1 | 5 => 1 | 9 => 1 | 10 => -1 | _ => 0
  | 1 => match i.1 with | 0 => -1 | 3 => 1 | 8 => -1 | _ => 0
  | 2 => match i.1 with | 3 => -1 | 5 => 1 | 12 => 1 | 14 => -1 | _ => 0
  | 3 => match i.1 with | 2 => 1 | 5 => -1 | 8 => 1 | _ => 0
  | 4 => match i.1 with | 0 => 1 | 2 => -1 | 3 => -1 | _ => 0
  | 5 => if i.1 == 11 then -1 else 0
  | 6 => match i.1 with | 0 => 1 | 1 => -1 | 2 => -1 | _ => 0
  | 7 => match i.1 with | 6 => -1 | 8 => 1 | 10 => 1 | 11 => -1 | _ => 0
  | 8 => match i.1 with | 1 => -1 | 2 => 1 | _ => 0
  | 9 => match i.1 with | 3 => 1 | 5 => -1 | 6 => 1 | 8 => -1 | 9 => -1 | 11 => 1 | _ => 0
  | 10 => match i.1 with | 3 => 1 | 4 => -1 | 5 => -1 | 9 => -1 | 10 => 1 | 11 => 1 | _ => 0
  | 11 => if i.1 == 8 then 1 else 0
  | 12 => match i.1 with | 6 => -1 | 8 => 1 | 9 => 1 | 11 => -1 | _ => 0
  | 13 => match i.1 with | 0 => -1 | 2 => 1 | _ => 0
  | 14 => match i.1 with | 10 => 1 | 11 => -1 | _ => 0
  | 15 => match i.1 with | 9 => 1 | 10 => -1 | 11 => -1 | 12 => -1 | 13 => 1 | 14 => 1 | _ => 0
  | 16 => match i.1 with | 1 => 1 | 2 => -1 | 4 => -1 | 5 => 1 | _ => 0
  | 17 => if i.1 == 7 then -1 else 0
  | 18 => match i.1 with | 3 => -1 | 4 => 1 | 9 => 1 | 10 => -1 | 11 => -1 | 14 => 1 | _ => 0
  | 19 => match i.1 with | 0 => 1 | 3 => -1 | _ => 0
  | 20 => if i.1 == 5 then 1 else 0
  | 21 => match i.1 with | 1 => 1 | 4 => -1 | _ => 0
  | 22 => match i.1 with | 3 => 1 | 4 => -1 | 9 => -1 | 10 => 1 | _ => 0
  | 23 => if i.1 == 4 then -1 else 0
  | 24 => match i.1 with | 0 => -1 | 2 => 1 | 3 => 1 | 5 => -1 | _ => 0
  | 25 => match i.1 with | 1 => -1 | 2 => 1 | 4 => 1 | _ => 0
  | 26 => match i.1 with | 0 => 1 | 1 => -1 | _ => 0
  | 27 => match i.1 with | 0 => 1 | 2 => -1 | 4 => -1 | _ => 0
  | 28 => match i.1 with | 3 => 1 | 5 => -1 | 6 => 1 | 8 => -1 | 12 => -1 | 14 => 1 | _ => 0
  | 29 => if i.1 == 3 then -1 else 0
  | 30 => match i.1 with | 1 => -1 | 2 => 1 | 4 => 1 | 5 => -1 | 8 => 1 | _ => 0
  | 31 => if i.1 == 2 then 1 else 0
  | 32 => match i.1 with | 7 => -1 | 10 => 1 | 11 => -1 | _ => 0
  | 33 => match i.1 with | 0 => -1 | 3 => 1 | 6 => -1 | 7 => 1 | _ => 0
  | 34 => match i.1 with | 1 => 1 | 2 => -1 | 4 => -1 | 5 => 1 | 6 => -1 | 7 => 1 | _ => 0
  | 35 => if i.1 == 1 then 1 else 0
  | 36 => match i.1 with | 3 => 1 | 4 => -1 | 5 => -1 | _ => 0
  | 37 => match i.1 with | 1 => 1 | 2 => -1 | _ => 0
  | _ => 0

def gt_5x3x5_r38_V (q : Fin 38) (i : Fin 15) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 9 => 1 | 12 => 1 | 13 => 1 | 14 => 1 | _ => 0
  | 1 => match i.1 with | 8 => -1 | 9 => -1 | 12 => 1 | 14 => 1 | _ => 0
  | 2 => match i.1 with | 12 => 1 | 13 => 1 | _ => 0
  | 3 => match i.1 with | 8 => 1 | 9 => 1 | 13 => 1 | _ => 0
  | 4 => match i.1 with | 3 => -1 | 8 => -1 | 14 => 1 | _ => 0
  | 5 => match i.1 with | 9 => -1 | 10 => -1 | 11 => -1 | 12 => 1 | 13 => 1 | 14 => 1 | _ => 0
  | 6 => match i.1 with | 7 => -1 | 13 => 1 | _ => 0
  | 7 => match i.1 with | 9 => 1 | 13 => 1 | _ => 0
  | 8 => if i.1 == 2 then 1 else 0
  | 9 => match i.1 with | 12 => 1 | 13 => 1 | _ => 0
  | 10 => match i.1 with | 12 => 1 | 13 => 1 | 14 => 1 | _ => 0
  | 11 => match i.1 with | 9 => -1 | 11 => -1 | 12 => 1 | 14 => 1 | _ => 0
  | 12 => match i.1 with | 9 => -1 | 12 => 1 | _ => 0
  | 13 => match i.1 with | 3 => -1 | 7 => -1 | 13 => 1 | _ => 0
  | 14 => match i.1 with | 9 => 1 | 10 => 1 | _ => 0
  | 15 => if i.1 == 13 then 1 else 0
  | 16 => match i.1 with | 9 => 1 | 11 => 1 | _ => 0
  | 17 => match i.1 with | 6 => -1 | 7 => -1 | 9 => 1 | 10 => 1 | _ => 0
  | 18 => match i.1 with | 12 => 1 | 14 => 1 | _ => 0
  | 19 => match i.1 with | 6 => -1 | 8 => -1 | 12 => 1 | 14 => 1 | _ => 0
  | 20 => match i.1 with | 5 => 1 | 8 => -1 | 9 => -1 | 11 => -1 | 14 => 1 | _ => 0
  | 21 => match i.1 with | 7 => -1 | 9 => 1 | 10 => 1 | 11 => 1 | 13 => 1 | _ => 0
  | 22 => match i.1 with | 12 => 1 | 14 => 1 | _ => 0
  | 23 => match i.1 with | 4 => 1 | 7 => -1 | 9 => -1 | 10 => -1 | 13 => 1 | _ => 0
  | 24 => match i.1 with | 8 => -1 | 9 => -1 | 14 => 1 | _ => 0
  | 25 => match i.1 with | 4 => 1 | 7 => -1 | 9 => 1 | 11 => 1 | 13 => 1 | _ => 0
  | 26 => if i.1 == 0 then 1 else 0
  | 27 => match i.1 with | 7 => -1 | 9 => -1 | 13 => 1 | _ => 0
  | 28 => match i.1 with | 12 => 1 | 13 => 1 | _ => 0
  | 29 => match i.1 with | 3 => 1 | 6 => -1 | 12 => 1 | _ => 0
  | 30 => match i.1 with | 9 => 1 | 11 => 1 | 13 => 1 | _ => 0
  | 31 => match i.1 with | 3 => 1 | 4 => 1 | 5 => 1 | 7 => -1 | 13 => 1 | _ => 0
  | 32 => match i.1 with | 10 => -1 | 13 => 1 | _ => 0
  | 33 => match i.1 with | 6 => -1 | 9 => 1 | _ => 0
  | 34 => if i.1 == 13 then 1 else 0
  | 35 => match i.1 with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0
  | 36 => if i.1 == 9 then 1 else 0
  | 37 => match i.1 with | 2 => 1 | 4 => 1 | 7 => -1 | 13 => 1 | _ => 0
  | _ => 0

def gt_5x3x5_r38_W (q : Fin 38) (i : Fin 15) : ℤ :=
  match q.1 with
  | 0 => match i.1 with | 2 => 1 | 4 => 1 | 6 => 1 | 8 => 1 | 12 => 1 | 13 => 1 | 14 => 1 | _ => 0
  | 1 => match i.1 with | 2 => -1 | 4 => -1 | 9 => 1 | _ => 0
  | 2 => match i.1 with | 11 => 1 | 13 => 1 | 14 => 1 | _ => 0
  | 3 => match i.1 with | 2 => 1 | 4 => 1 | _ => 0
  | 4 => match i.1 with | 2 => 1 | 5 => 1 | 6 => 1 | _ => 0
  | 5 => if i.1 == 12 then 1 else 0
  | 6 => match i.1 with | 1 => 1 | 2 => 1 | 3 => 1 | _ => 0
  | 7 => match i.1 with | 2 => 1 | 4 => 1 | 6 => 1 | 8 => 1 | 9 => -1 | 10 => -1 | 13 => 1 | 14 => 1 | _ => 0
  | 8 => match i.1 with | 0 => 1 | 1 => 1 | 3 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | 9 => match i.1 with | 2 => 1 | 4 => 1 | 6 => 1 | 8 => 1 | 14 => 1 | _ => 0
  | 10 => match i.1 with | 12 => 1 | 13 => 1 | 14 => 1 | _ => 0
  | 11 => match i.1 with | 2 => -1 | 4 => -1 | 9 => 1 | 11 => 1 | _ => 0
  | 12 => match i.1 with | 2 => 1 | 4 => 1 | 6 => 1 | 8 => 1 | 13 => 1 | 14 => 1 | _ => 0
  | 13 => match i.1 with | 1 => 1 | 2 => 1 | 5 => 1 | 6 => 1 | _ => 0
  | 14 => match i.1 with | 9 => 1 | 10 => 1 | 12 => 1 | _ => 0
  | 15 => if i.1 == 14 then 1 else 0
  | 16 => match i.1 with | 2 => -1 | 4 => -1 | 5 => 1 | 7 => 1 | 9 => 1 | 10 => 1 | 11 => 1 | _ => 0
  | 17 => if i.1 == 9 then 1 else 0
  | 18 => if i.1 == 14 then 1 else 0
  | 19 => match i.1 with | 2 => -1 | 9 => 1 | _ => 0
  | 20 => if i.1 == 5 then 1 else 0
  | 21 => if i.1 == 3 then 1 else 0
  | 22 => match i.1 with | 2 => 1 | 4 => 1 | 6 => 1 | 8 => 1 | 14 => 1 | _ => 0
  | 23 => match i.1 with | 3 => 1 | 7 => 1 | _ => 0
  | 24 => match i.1 with | 2 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 0
  | 25 => match i.1 with | 3 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | 26 => if i.1 == 0 then 1 else 0
  | 27 => match i.1 with | 3 => -1 | 5 => 1 | 6 => 1 | _ => 0
  | 28 => match i.1 with | 11 => 1 | 13 => 1 | _ => 0
  | 29 => match i.1 with | 2 => 1 | 6 => 1 | _ => 0
  | 30 => match i.1 with | 2 => -1 | 4 => -1 | 9 => 1 | 10 => 1 | 11 => 1 | _ => 0
  | 31 => if i.1 == 1 then 1 else 0
  | 32 => match i.1 with | 9 => 1 | 10 => 1 | _ => 0
  | 33 => if i.1 == 9 then 1 else 0
  | 34 => match i.1 with | 9 => 1 | 10 => 1 | 11 => 1 | _ => 0
  | 35 => if i.1 == 0 then 1 else 0
  | 36 => match i.1 with | 2 => 1 | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 1 | 8 => 1 | 12 => 1 | 13 => 1 | 14 => 1 | _ => 0
  | 37 => match i.1 with | 1 => 1 | 3 => 1 | 5 => 1 | 7 => 1 | _ => 0
  | _ => 0


/-- Kernel-verified exact integer bilinear decomposition `gt_5x3x5_r38` (rank `38`). -/
theorem gt_5x3x5_r38_exact :
    IsExactIntScheme gt_5x3x5_r38_U gt_5x3x5_r38_V gt_5x3x5_r38_W (gtTensor 5 3 false false) :=
  isExactIntScheme_of_checkBool (by decide)


/-- Corollary (via Theorem 3(a)): Exact integer `TRMM` (`ug`) schemes for all six rectangular shapes
`⟨3,3,2:11⟩`, `⟨4,4,2:18⟩`, `⟨3,3,4:22⟩`, `⟨4,4,3:27⟩`, `⟨4,4,5:44⟩`, and `⟨5,5,3:38⟩`. -/
theorem rectangular_ug_trmm_all_six_exact :
    (∃ U V W, IsExactIntScheme U V W (ugTensor 3 2) ∧ (U : Fin 11 → _ → ℤ) = U) ∧
    (∃ U V W, IsExactIntScheme U V W (ugTensor 4 2) ∧ (U : Fin 18 → _ → ℤ) = U) ∧
    (∃ U V W, IsExactIntScheme U V W (ugTensor 3 4) ∧ (U : Fin 22 → _ → ℤ) = U) ∧
    (∃ U V W, IsExactIntScheme U V W (ugTensor 4 3) ∧ (U : Fin 27 → _ → ℤ) = U) ∧
    (∃ U V W, IsExactIntScheme U V W (ugTensor 4 5) ∧ (U : Fin 44 → _ → ℤ) = U) ∧
    (∃ U V W, IsExactIntScheme U V W (ugTensor 5 3) ∧ (U : Fin 38 → _ → ℤ) = U) :=
  ⟨⟨_, _, _, ggUp_to_ug_trilinear_duality ggUp_3x2x3_r11_exact, rfl⟩,
   ⟨_, _, _, ggUp_to_ug_trilinear_duality ggUp_4x2x4_r18_exact, rfl⟩,
   ⟨_, _, _, ggUp_to_ug_trilinear_duality ggUp_3x4x3_r22_exact, rfl⟩,
   ⟨_, _, _, ggUp_to_ug_trilinear_duality ggUp_4x3x4_r27_exact, rfl⟩,
   ⟨_, _, _, ggUp_to_ug_trilinear_duality ggUp_4x5x4_r44_exact, rfl⟩,
   ⟨_, _, _, ggUp_to_ug_trilinear_duality ggUp_5x3x5_r38_exact, rfl⟩⟩

end StmmBlockRecursion
