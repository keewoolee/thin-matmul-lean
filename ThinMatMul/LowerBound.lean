module

public import ThinMatMul.RankAlgebra

/-!
# The quadratic lower bound

Restricting the second input of `⟨N, N, K⟩` to one column (`K ≥ 1`) and flattening shows that
every decomposition has at least `N²` terms: the `N² × N²` identity matrix factors through the
`R` rank-one terms.
-/

@[expose] public section

namespace ThinMatMul

theorem sq_le_tensorRank_matMulTensor {F : Type*} [Field F] {N K : ℕ} (hK : 0 < K) :
    N ^ 2 ≤ tensorRank (matMulTensor F N N K) := by
  refine le_tensorRank fun R ⟨u, v, w, h⟩ ↦ ?_
  let k0 : Fin K := ⟨0, hK⟩
  let P : Matrix (Fin N × Fin N) (Fin R) F := fun a r ↦ u r a
  let Q : Matrix (Fin R) (Fin N × Fin N) F := fun r ij ↦ v r (ij.2, k0) * w r (k0, ij.1)
  have hPQ : P * Q = 1 := by
    ext a ij
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := h a (ij.2, k0) (k0, ij.1)
    simp only [mul_assoc] at this
    rw [← this]
    simp only [matMulTensor, mmT, Prod.ext_iff]
    exact if_congr (by tauto) rfl rfl
  calc N ^ 2 = (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) F).rank := by simp [sq]
    _ = (P * Q).rank := by rw [hPQ]
    _ ≤ P.rank := Matrix.rank_mul_le_left P Q
    _ ≤ Fintype.card (Fin R) := Matrix.rank_le_card_width P
    _ = R := Fintype.card_fin R

end ThinMatMul
