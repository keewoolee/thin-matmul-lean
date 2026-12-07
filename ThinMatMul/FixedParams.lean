module

public import ThinMatMul.Schoenhage
public import ThinMatMul.Extraction

/-!
# The rank bound for fixed weights

For weights `m` and `w`, the restricted tensor power of Schönhage's identity
(`hasRankLE_schoenhage`) has inner dimension `J = C(M,m) 2^m`, every column of `A` has `2^m`
free entries and every row of `B` has at least `C(M-m, w)` free entries. When
`J 2^I ≤ 2^{2^m}` and `J 2^K ≤ 2^{C(M-m,w)}`, dense extraction gives
`R(⟨I, J, K⟩) ≤ W_{≥m}`.
-/

@[expose] public section

namespace ThinMatMul

theorem hasRankLE_fixed (F : Type*) [Field F] {M m w I K : ℕ}
    (h1 : M.choose m * 2 ^ m * 2 ^ I ≤ 2 ^ (2 ^ m))
    (h2 : M.choose m * 2 ^ m * 2 ^ K ≤ 2 ^ ((M - m).choose w)) :
    HasRankLE (matMulTensor F I (M.choose m * 2 ^ m) K) (Wge M m) := by
  have hcard : Fintype.card (Inner M m) = M.choose m * 2 ^ m := by
    rw [Fintype.card_subtype]
    exact card_wt_eq M 2 m
  have hA : ∀ j, Fintype.card (Inner M m) * 2 ^ I ≤ 2 ^ (supA M m j).card := by
    intro j
    have hsize : (supA M m j).card = 2 ^ m := by
      rw [supA, card_binary_supported j.val, j.prop]
    rw [hcard, hsize]
    exact h1
  have hB : ∀ j, Fintype.card (Inner M m) * 2 ^ K ≤ 2 ^ (supB M m w j).card := by
    intro j
    have hsize : (M - m).choose w ≤ (supB M m w j).card := by
      have hlow := choose_le_card_binary_disjoint j.val w
      rw [j.prop] at hlow
      refine hlow.trans (le_of_eq ?_)
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1
      ext k
      simp [supB, and_comm]
    rw [hcard]
    exact h2.trans (Nat.pow_le_pow_right two_pos hsize)
  have hsparse := (hasRankLE_schoenhage F M m w).extract hA hB
  let e : Inner M m ≃ Fin (M.choose m * 2 ^ m) := Fintype.equivFinOfCardEq hcard
  exact hsparse.mmT_comp Function.injective_id e.symm.injective Function.injective_id

end ThinMatMul
