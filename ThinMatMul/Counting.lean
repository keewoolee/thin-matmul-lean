module

public import Mathlib

/-!
# Counting lemmas

Hamming weights of vectors `Fin M → β`, the number of vectors of a given weight, the sizes of
the supports used in the paper, the quantity `W_{≥m} = ∑_{ℓ=m}^{M} C(M,ℓ) 4^ℓ`, and the
central binomial lower bound `2^n ≤ (n+1) C(n, ⌊n/2⌋)`.
-/

@[expose] public section

namespace ThinMatMul

open Finset

/-- Hamming weight: the number of nonzero coordinates. -/
def wt {M : ℕ} {β : Type*} [Zero β] [DecidableEq β] (v : Fin M → β) : ℕ :=
  #(univ.filter fun s ↦ v s ≠ 0)

/-- `W_{≥m} = ∑_{ℓ=m}^{M} C(M,ℓ) 4^ℓ`. -/
def Wge (M m : ℕ) : ℕ :=
  ∑ ℓ ∈ Icc m M, M.choose ℓ * 4 ^ ℓ

/-- There are `C(M,ℓ) q^ℓ` vectors in `[q+1]^M` of weight `ℓ`. -/
theorem card_wt_eq (M q ℓ : ℕ) :
    #(univ.filter fun t : Fin M → Fin (q + 1) ↦ wt t = ℓ) = M.choose ℓ * q ^ ℓ := by
  have H : Set.MapsTo (fun t : Fin M → Fin (q + 1) ↦ univ.filter fun s ↦ t s ≠ 0)
      (univ.filter fun t : Fin M → Fin (q + 1) ↦ wt t = ℓ)
      (powersetCard ℓ (univ : Finset (Fin M)) : Set (Finset (Fin M))) := by
    intro t ht
    simp only [mem_coe, mem_filter, mem_univ, true_and, mem_powersetCard] at ht ⊢
    exact ⟨subset_univ _, ht⟩
  rw [card_eq_sum_card_fiberwise H, sum_const_nat (m := q ^ ℓ), card_powersetCard, card_univ,
    Fintype.card_fin]
  intro S hS
  rw [mem_powersetCard] at hS
  have : (univ.filter fun t : Fin M → Fin (q + 1) ↦ wt t = ℓ).filter
      (fun t ↦ (univ.filter fun s ↦ t s ≠ 0) = S) =
      Fintype.piFinset fun s ↦ if s ∈ S then univ.erase 0 else {0} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, rfl⟩ s
      by_cases h : t s = 0 <;> simp [h]
    · intro h
      have hS' : (univ.filter fun s ↦ t s ≠ 0) = S := by
        ext s
        have := h s
        split_ifs at this with hs <;> simp_all
      refine ⟨?_, hS'⟩
      rw [wt, hS', hS.2]
  rw [this, Fintype.card_piFinset]
  simp only [apply_ite card, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    card_singleton, add_tsub_cancel_right, prod_ite_mem, univ_inter, prod_const, hS.2]

/-- There are `W_{≥m}` vectors in `[5]^M` of weight at least `m`. -/
theorem card_wt_ge (M m : ℕ) :
    #(univ.filter fun t : Fin M → Fin 5 ↦ m ≤ wt t) = Wge M m := by
  have H : Set.MapsTo (fun t : Fin M → Fin 5 ↦ wt t)
      (univ.filter fun t : Fin M → Fin 5 ↦ m ≤ wt t) (Icc m M) := by
    intro t ht
    simp only [mem_coe, mem_filter, mem_univ, true_and] at ht
    refine mem_Icc.2 ⟨ht, ?_⟩
    calc wt t ≤ #(univ : Finset (Fin M)) := card_filter_le _ _
      _ = M := by rw [card_univ, Fintype.card_fin]
  rw [card_eq_sum_card_fiberwise H, Wge]
  refine sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [filter_filter, filter_congr fun t _ ↦
    (⟨And.right, fun h ↦ ⟨h ▸ (mem_Icc.1 hℓ).1, h⟩⟩ : m ≤ wt t ∧ wt t = ℓ ↔ wt t = ℓ)]
  exact card_wt_eq M 4 ℓ

/-- The binary vectors vanishing outside the support of `j` number `2^{wt j}`. -/
theorem card_binary_supported {M n : ℕ} (j : Fin M → Fin (n + 1)) :
    #(univ.filter fun i : Fin M → Fin 2 ↦ ∀ s, j s = 0 → i s = 0) = 2 ^ wt j := by
  have : (univ.filter fun i : Fin M → Fin 2 ↦ ∀ s, j s = 0 → i s = 0) =
      Fintype.piFinset fun s ↦ if j s = 0 then {0} else univ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun s ↦ ?_
    split_ifs with h <;> simp [h]
  rw [this, Fintype.card_piFinset]
  simp [apply_ite card, prod_ite, wt]

/-- The binary vectors of weight `w` vanishing on the support of `j` number at least
`C(M - wt j, w)` (in fact exactly that many). -/
theorem choose_le_card_binary_disjoint {M n : ℕ} (j : Fin M → Fin (n + 1)) (w : ℕ) :
    (M - wt j).choose w ≤
      #(univ.filter fun k : Fin M → Fin 2 ↦ wt k = w ∧ ∀ s, j s ≠ 0 → k s = 0) := by
  have hZ : #(univ.filter fun s ↦ j s = 0) = M - wt j := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin M))) (fun s ↦ j s = 0)
    rw [card_univ, Fintype.card_fin] at this
    simp only [wt, ne_eq]
    omega
  rw [← hZ, ← card_powersetCard]
  refine card_le_card_of_injOn (fun U s ↦ if s ∈ U then 1 else 0) ?_ ?_
  · intro U hU
    simp only [mem_coe, mem_powersetCard] at hU
    have hw : (univ.filter fun s ↦ (if s ∈ U then (1 : Fin 2) else 0) ≠ 0) = U := by
      ext s
      by_cases hs : s ∈ U <;> simp [hs]
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    refine ⟨by rw [wt, hw, hU.2], fun s hs ↦ ite_eq_right fun hsU ↦ hs ?_⟩
    simpa using hU.1 hsU
  · intro U _ V _ hUV
    ext s
    have := congr_fun hUV s
    simp only at this
    split_ifs at this <;> simp_all

/-- The central binomial coefficient is at least the average `2^n / (n + 1)`. -/
theorem two_pow_le_succ_mul_choose_half (n : ℕ) : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
  rw [← Nat.sum_range_choose]
  calc ∑ i ∈ range (n + 1), n.choose i ≤ #(range (n + 1)) • n.choose (n / 2) :=
        sum_le_card_nsmul _ _ _ fun i _ ↦ Nat.choose_le_middle i n
    _ = (n + 1) * n.choose (n / 2) := by rw [card_range, smul_eq_mul]

end ThinMatMul
