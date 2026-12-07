module

public import Mathlib

/-!
# Tensor rank and matrix multiplication tensors

A three-way tensor over a commutative ring `F` is a function `T : α → β → γ → F`, listing the
coefficient of `a_a b_b c_c` in a trilinear form. A decomposition with `R` rank-one terms is a
family of linear forms `u r`, `v r`, `w r` with `T a b c = ∑ r, u r a * v r b * w r c` for every
coefficient. Comparing coefficients, rather than values on matrices, makes this the polynomial
identity of the paper over every field, finite fields included.
-/

@[expose] public section

namespace ThinMatMul

open Finset

universe u

variable {F : Type*} [CommRing F]

/-- `T` is a sum of `R` rank-one tensors. -/
def HasRankLE {α β γ : Type*} (T : α → β → γ → F) (R : ℕ) : Prop :=
  ∃ (u : Fin R → α → F) (v : Fin R → β → F) (w : Fin R → γ → F),
    ∀ a b c, T a b c = ∑ r, u r a * v r b * w r c

/-- The tensor rank of `T`: the least number of rank-one terms in a decomposition. -/
noncomputable def tensorRank {α β γ : Type*} (T : α → β → γ → F) : ℕ :=
  sInf {R | HasRankLE T R}

/-- The matrix multiplication tensor `⟨ι, κ, μ⟩` with index types `ι`, `κ`, `μ`: the coefficient
of `a_{ij} b_{j'k} c_{k'i'}` in `tr(ABC) = ∑ a_{ij} b_{jk} c_{ki}`. -/
def mmT (F : Type*) [CommRing F] (ι κ μ : Type*) [DecidableEq ι] [DecidableEq κ]
    [DecidableEq μ] : ι × κ → κ × μ → μ × ι → F :=
  fun a b c => if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then 1 else 0

/-- `⟨I, J, K⟩`: multiplying an `I × J` matrix by a `J × K` matrix. -/
abbrev matMulTensor (F : Type*) [CommRing F] (I J K : ℕ) :
    Fin I × Fin J → Fin J × Fin K → Fin K × Fin I → F :=
  mmT F (Fin I) (Fin J) (Fin K)

end ThinMatMul
