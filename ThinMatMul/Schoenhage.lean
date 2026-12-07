module

public import ThinMatMul.RankAlgebra
public import ThinMatMul.Counting

/-!
# Schönhage's identity at `x = 1` under weight restrictions

The local tensor `T = tr(A₀ B₀ C₀)` has row, inner and column index sets `[2]`, `[3]`, `[2]`,
with `a₁₀ = 0` and `b₁₁ = b₂₁ = 0`. Its `M`-th tensor power is the matrix multiplication tensor
of `A ∈ F^{[2]^M × [3]^M}` and `B ∈ F^{[3]^M × [2]^M}`, where column `j` of `A` is free in the rows
`i` with `i_s = 0` whenever `j_s = 0`, and row `j` of `B` is free in the columns `k` with
`k_s = 0` whenever `j_s ≠ 0`.

After restricting the inner index `j` to weight `m` and the column index `k` to weight `w`,
the `M`-th tensor power of Schönhage's five-term
formula `T̃(1)` equals the restricted tensor power of `T`, and at most `W_{≥m}` of its `5^M`
rank-one terms are nonzero.
-/

@[expose] public section

namespace ThinMatMul

open Finset

/-- Inner indices `j ∈ [3]^M` of weight `m`. -/
abbrev Inner (M m : ℕ) := {j : Fin M → Fin 3 // wt j = m}

/-- Column indices `k ∈ [2]^M` of weight `w`. -/
abbrev Col (M w : ℕ) := {k : Fin M → Fin 2 // wt k = w}

/-- The free rows of column `j` of `A`. -/
def supA (M m : ℕ) (j : Inner M m) : Finset (Fin M → Fin 2) :=
  univ.filter fun i ↦ ∀ s, j.val s = 0 → i s = 0

/-- The free columns (of weight `w`) of row `j` of `B`. -/
def supB (M m w : ℕ) (j : Inner M m) : Finset (Col M w) :=
  univ.filter fun k ↦ ∀ s, j.val s ≠ 0 → k.val s = 0

/-! ## The local identity -/

namespace Schoenhage

/-- The indicator `[x = p] [y = q]` of the single index `(p, q)`. -/
def e {n n' : ℕ} (p : Fin n) (q : Fin n') (x : Fin n) (y : Fin n') : ℤ :=
  if x = p ∧ y = q then 1 else 0

/-- The `A`-factors `u_t(i, j)` of Schönhage's five terms at `x = 1`. -/
def u : Fin 5 → Fin 2 → Fin 3 → ℤ :=
  ![fun i j ↦ -e 0 0 i j,
    fun i j ↦ e 0 0 i j + e 0 1 i j,
    fun i j ↦ e 0 0 i j + e 0 2 i j,
    fun i j ↦ e 0 0 i j + e 1 1 i j,
    fun i j ↦ e 0 0 i j + e 1 2 i j]

/-- The `B`-factors `v_t(j, k)` of Schönhage's five terms at `x = 1`. -/
def v : Fin 5 → Fin 3 → Fin 2 → ℤ :=
  ![fun j k ↦ e 1 0 j k + e 2 0 j k,
    fun j k ↦ e 1 0 j k + e 0 0 j k,
    fun j k ↦ e 2 0 j k,
    fun j k ↦ e 1 0 j k - e 0 1 j k,
    fun j k ↦ e 2 0 j k + e 0 1 j k]

/-- The `C`-factors `w_t(k, i)` of Schönhage's five terms at `x = 1`. -/
def w : Fin 5 → Fin 2 → Fin 2 → ℤ :=
  ![fun k i ↦ e 0 0 k i + e 0 1 k i,
    fun k i ↦ e 0 0 k i,
    fun k i ↦ e 0 0 k i - e 1 0 k i,
    fun k i ↦ e 0 1 k i,
    fun k i ↦ e 0 1 k i + e 1 0 k i]

/-- The coefficient of `a_{ij} b_{j'k} c_{k'i'}` in Schönhage's five-term sum. -/
def G (i : Fin 2) (j j' : Fin 3) (k k' i' : Fin 2) : ℤ :=
  u 0 i j * v 0 j' k * w 0 k' i' + u 1 i j * v 1 j' k * w 1 k' i' +
    u 2 i j * v 2 j' k * w 2 k' i' + u 3 i j * v 3 j' k * w 3 k' i' +
    u 4 i j * v 4 j' k * w 4 k' i'

/-- The coefficient of `a_{ij} b_{j'k} c_{k'i'}` in the local tensor `tr(A₀ B₀ C₀)`. -/
def T (i : Fin 2) (j j' : Fin 3) (k k' i' : Fin 2) : ℤ :=
  if j = j' ∧ k = k' ∧ i' = i ∧ (j = 0 → i = 0) ∧ (j' ≠ 0 → k = 0) then 1 else 0

theorem G_eq_T_of_T_ne_zero :
    ∀ i j j' k k' i', T i j j' k k' i' ≠ 0 → G i j j' k k' i' = T i j j' k k' i' := by
  decide

theorem G_ne_zero_a :
    ∀ i j j' k k' i', G i j j' k k' i' ≠ 0 → ¬ (j = 0 ∧ j' ≠ 0) := by
  decide

theorem G_ne_zero_b :
    ∀ i j j' k k' i', G i j j' k k' i' ≠ 0 → (j ≠ 0 ↔ j' ≠ 0) → ¬ (k' = 0 ∧ k ≠ 0) := by
  decide

theorem G_eq_T_c :
    ∀ i j j' k k' i', G i j j' k k' i' ≠ 0 → (j ≠ 0 ↔ j' ≠ 0) → (k' ≠ 0 ↔ k ≠ 0) →
      G i j j' k k' i' = T i j j' k k' i' := by
  decide

theorem u_zero_ne_zero : ∀ i j, u 0 i j ≠ 0 → j = 0 := by
  decide

/-! ## Weights -/

/-- If `y` has smaller weight than `x`, some coordinate is nonzero in `x` and zero in `y`. -/
theorem exists_ne_zero_eq_zero_of_wt_lt {M : ℕ} {β β' : Type*} [Zero β] [DecidableEq β]
    [Zero β'] [DecidableEq β'] {x : Fin M → β} {y : Fin M → β'} (h : wt y < wt x) :
    ∃ s, x s ≠ 0 ∧ y s = 0 := by
  by_contra hne
  push Not at hne
  refine absurd (card_le_card fun s hs ↦ ?_) (not_le.2 h)
  simp only [mem_filter, mem_univ, true_and] at hs ⊢
  exact hne s hs

/-- If `x` and `y` have equal weight and the support of `x` lies in the support of `y`, the
supports agree. -/
theorem ne_zero_iff_of_wt_eq {M : ℕ} {β β' : Type*} [Zero β] [DecidableEq β]
    [Zero β'] [DecidableEq β'] {x : Fin M → β} {y : Fin M → β'} (hxy : wt x = wt y)
    (h : ∀ s, x s ≠ 0 → y s ≠ 0) (s : Fin M) : x s ≠ 0 ↔ y s ≠ 0 := by
  have hsub : (univ.filter fun s ↦ x s ≠ 0) ⊆ univ.filter fun s ↦ y s ≠ 0 := fun s hs ↦ by
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact h s hs
  have := Finset.ext_iff.1 (eq_of_subset_of_card_le hsub hxy.ge) s
  simpa only [mem_filter, mem_univ, true_and] using this

/-! ## The tensor power -/

/-- The `A`-factor of the rank-one term `t` of the `M`-th tensor power. -/
def U {M : ℕ} (t : Fin M → Fin 5) (i : Fin M → Fin 2) (j : Fin M → Fin 3) : ℤ :=
  ∏ s, u (t s) (i s) (j s)

/-- The `B`-factor of the rank-one term `t` of the `M`-th tensor power. -/
def V {M : ℕ} (t : Fin M → Fin 5) (j : Fin M → Fin 3) (k : Fin M → Fin 2) : ℤ :=
  ∏ s, v (t s) (j s) (k s)

/-- The `C`-factor of the rank-one term `t` of the `M`-th tensor power. -/
def W {M : ℕ} (t : Fin M → Fin 5) (k i : Fin M → Fin 2) : ℤ :=
  ∏ s, w (t s) (k s) (i s)

/-- On the weight-restricted coordinates, the `M`-th power of `G` equals that of `T`. -/
theorem prod_G_eq_prod_T {M : ℕ} {i i' : Fin M → Fin 2} {j j' : Fin M → Fin 3}
    {k k' : Fin M → Fin 2} (hj : wt j = wt j') (hk : wt k = wt k') :
    ∏ s, G (i s) (j s) (j' s) (k s) (k' s) (i' s) =
      ∏ s, T (i s) (j s) (j' s) (k s) (k' s) (i' s) := by
  by_cases h : ∀ s, G (i s) (j s) (j' s) (k s) (k' s) (i' s) ≠ 0
  · have hjj : ∀ s, j s ≠ 0 ↔ j' s ≠ 0 := fun s ↦
      (ne_zero_iff_of_wt_eq hj.symm (fun s hs ↦ by
        by_contra h0
        exact G_ne_zero_a _ _ _ _ _ _ (h s) ⟨h0, hs⟩) s).symm
    have hkk : ∀ s, k' s ≠ 0 ↔ k s ≠ 0 := fun s ↦
      (ne_zero_iff_of_wt_eq hk (fun s hs ↦ by
        by_contra h0
        exact G_ne_zero_b _ _ _ _ _ _ (h s) (hjj s) ⟨h0, hs⟩) s).symm
    exact prod_congr rfl fun s _ ↦ G_eq_T_c _ _ _ _ _ _ (h s) (hjj s) (hkk s)
  · push Not at h
    obtain ⟨s, hs⟩ := h
    rw [prod_eq_zero (mem_univ s) hs, prod_eq_zero (mem_univ s)]
    by_contra hT
    exact hT ((G_eq_T_of_T_ne_zero _ _ _ _ _ _ hT).symm.trans hs)

/-- The rank-one terms of weight at least `m` sum to the `M`-th power of `T` on the
weight-restricted coordinates. -/
theorem sum_filter_eq_prod_T {M m : ℕ} {i i' : Fin M → Fin 2} {j j' : Fin M → Fin 3}
    {k k' : Fin M → Fin 2} (hj : wt j = m) (hj' : wt j' = m) (hk : wt k = wt k') :
    ∑ t ∈ univ.filter (fun t : Fin M → Fin 5 ↦ m ≤ wt t), U t i j * V t j' k * W t k' i' =
      ∏ s, T (i s) (j s) (j' s) (k s) (k' s) (i' s) := by
  rw [sum_filter_of_ne fun t _ ht ↦ ?_]
  · have hG : ∀ s, ∑ r, u r (i s) (j s) * v r (j' s) (k s) * w r (k' s) (i' s) =
        G (i s) (j s) (j' s) (k s) (k' s) (i' s) := fun s ↦ by
      simp only [Fin.sum_univ_five, G]
    simp only [U, V, W, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun s r ↦ u r (i s) (j s) * v r (j' s) (k s) * w r (k' s) (i' s))]
    simp only [hG]
    exact prod_G_eq_prod_T (hj.trans hj'.symm) hk
  · by_contra hlt
    obtain ⟨s, hjs, hts⟩ := exists_ne_zero_eq_zero_of_wt_lt (x := j) (y := t) (by omega)
    refine ht ?_
    rw [U, prod_eq_zero (mem_univ s) (by
      rw [hts]
      by_contra hu
      exact hjs (u_zero_ne_zero _ _ hu)), zero_mul, zero_mul]

/-- The `M`-th power of `T` is the matrix multiplication tensor with the zero patterns. -/
theorem prod_T {M : ℕ} (i i' : Fin M → Fin 2) (j j' : Fin M → Fin 3) (k k' : Fin M → Fin 2) :
    ∏ s, T (i s) (j s) (j' s) (k s) (k' s) (i' s) =
      if j = j' ∧ k = k' ∧ i' = i ∧ (∀ s, j s = 0 → i s = 0) ∧ (∀ s, j' s ≠ 0 → k s = 0)
      then 1 else 0 := by
  simp only [T, Finset.prod_boole, mem_univ, true_imp_iff, funext_iff, forall_and]

end Schoenhage

/-- Schönhage's identity at `x = 1` under weight restrictions, as a rank bound: the restricted
tensor power `R_{m,w}(T^{⊗M})` is the sum of at most `W_{≥m}` rank-one terms, over every
commutative ring. -/
theorem hasRankLE_schoenhage (F : Type*) [CommRing F] (M m w : ℕ) :
    HasRankLE (mmTpat F (supA M m) (supB M m w)) (Wge M m) := by
  rw [← card_wt_ge M m]
  refine hasRankLE_of_finset _ (fun t a ↦ (Schoenhage.U t a.1 a.2.val : F))
    (fun t b ↦ (Schoenhage.V t b.1.val b.2.val : F))
    (fun t c ↦ (Schoenhage.W t c.1.val c.2 : F)) ?_
  rintro ⟨i, j⟩ ⟨j', k⟩ ⟨k', i'⟩
  simp only [← Int.cast_mul, ← Int.cast_sum]
  rw [Schoenhage.sum_filter_eq_prod_T j.prop j'.prop (k.prop.trans k'.prop.symm),
    Schoenhage.prod_T]
  simp only [mmTpat, supA, supB, mem_filter, mem_univ, true_and, Subtype.ext_iff]
  push_cast
  exact if_congr (by tauto) rfl rfl

end ThinMatMul
