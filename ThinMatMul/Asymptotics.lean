module

public import ThinMatMul.Counting

/-!
# Parameter selection

For `0 ≤ α < 2 / (5 log₂ 5)` we choose, for every `N ≥ 1`, parameters `M, m, w, I, K` that
satisfy the support-size conditions of `hasRankLE_fixed`, cover `N` (`N ≤ S = IJ` with
`J = C(M,m) 2^m`), cover the width (`⌊N^α⌋ ≤ K²`), and keep the term count linear
(`W_{≥m} ≤ C N`).

Following the paper: fix a rational rate `4/5 < ρ < 1 - α log₂ 5 / 2` (concretely
`ρ = a/b = (4k+1)/(5k)` for large `k`), take `m = ⌈ρ M⌉`,
`w = ⌊(M - m)/2⌋`, `I = 2^{m-1}`, `K = ⌊C(M-m, w)/2⌋`, and the least admissible `M` with
`S ≥ N`.
-/

@[expose] public section

namespace ThinMatMul

open Finset Filter

namespace ParamSel

/-- The weight `m = ⌈aM/b⌉`. -/
def mw (a b M : ℕ) : ℕ := (a * M + b - 1) / b

variable {a b : ℕ}

theorem mul_le_mul_mw (hb : 0 < b) (M : ℕ) : a * M ≤ b * mw a b M := by
  have h := Nat.lt_div_mul_add (a := a * M + b - 1) hb
  unfold mw
  rw [mul_comm b]
  omega

theorem mul_mw_lt (hb : 0 < b) (M : ℕ) : b * mw a b M < a * M + b := by
  have h := Nat.div_mul_le_self (a * M + b - 1) b
  unfold mw
  rw [mul_comm b]
  omega

theorem mw_le (hb : 0 < b) (hab : a ≤ b) (M : ℕ) : mw a b M ≤ M := by
  have h := mul_mw_lt (a := a) hb M
  have h' : a * M ≤ b * M := Nat.mul_le_mul_right M hab
  have : b * mw a b M < b * (M + 1) := by rw [mul_add, mul_one]; omega
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left this)

theorem le_two_mul_mw (hb : 0 < b) (h2 : b ≤ 2 * a) (M : ℕ) : M ≤ 2 * mw a b M := by
  have h := mul_le_mul_mw (a := a) hb M
  have h' : b * M ≤ 2 * a * M := Nat.mul_le_mul_right M h2
  have : b * M ≤ b * (2 * mw a b M) := by
    calc b * M ≤ 2 * (a * M) := by rw [← mul_assoc]; exact h'
      _ ≤ 2 * (b * mw a b M) := Nat.mul_le_mul_left 2 h
      _ = b * (2 * mw a b M) := by ring
  exact Nat.le_of_mul_le_mul_left this hb

theorem mw_le_mw_succ (M : ℕ) : mw a b M ≤ mw a b (M + 1) := by
  unfold mw
  apply Nat.div_le_div_right
  rw [mul_add, mul_one]
  omega

theorem mw_succ_le (hb : 0 < b) (hab : a ≤ b) (M : ℕ) : mw a b (M + 1) ≤ mw a b M + 1 := by
  unfold mw
  calc (a * (M + 1) + b - 1) / b ≤ (a * M + b - 1 + b) / b := by
        apply Nat.div_le_div_right
        rw [mul_add, mul_one]
        omega
    _ = (a * M + b - 1) / b + 1 := Nat.add_div_right _ hb

theorem sub_mul_lt (hb : 0 < b) (hab : a ≤ b) (M : ℕ) :
    (b - a) * M < b * (M - mw a b M + 1) := by
  have h := mul_mw_lt (a := a) hb M
  have hm := mw_le hb hab M
  have e1 : b * (M - mw a b M + 1) = b * (M - mw a b M) + b := by ring
  have e2 : b * (M - mw a b M) + b * mw a b M = b * M := by
    rw [← mul_add, Nat.sub_add_cancel hm]
  have e3 : (b - a) * M + a * M = b * M := by rw [← add_mul, Nat.sub_add_cancel hab]
  omega

/-- `W_{ℓ+1} / W_ℓ = 4 (M - ℓ) / (ℓ + 1) ≤ 4 (b - a) / a` for `ℓ ≥ m`. -/
theorem mul_W_succ_le (hb : 0 < b) (hab : a ≤ b) {M ℓ : ℕ} (hℓ : mw a b M ≤ ℓ) :
    a * (M.choose (ℓ + 1) * 4 ^ (ℓ + 1)) ≤ 4 * (b - a) * (M.choose ℓ * 4 ^ ℓ) := by
  have h1 := Nat.choose_succ_right_eq M ℓ
  have h2 : a * (M - ℓ) ≤ (b - a) * (ℓ + 1) := by
    rcases le_total ℓ M with h | h
    · have e1 : a * (M - ℓ) + a * ℓ = a * M := by rw [← mul_add, Nat.sub_add_cancel h]
      have e2 : (b - a) * (ℓ + 1) + a * (ℓ + 1) = b * (ℓ + 1) := by
        rw [← add_mul, Nat.sub_add_cancel hab]
      have e3 : b * mw a b M ≤ b * ℓ := Nat.mul_le_mul_left _ hℓ
      have e4 := mul_le_mul_mw (a := a) hb M
      have e5 : b * (ℓ + 1) = b * ℓ + b := by ring
      have e6 : a * (ℓ + 1) = a * ℓ + a := by ring
      omega
    · simp [Nat.sub_eq_zero_of_le h]
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos ℓ)
  calc a * (M.choose (ℓ + 1) * 4 ^ (ℓ + 1)) * (ℓ + 1)
        = 4 * 4 ^ ℓ * M.choose ℓ * (a * (M - ℓ)) := by
          rw [pow_succ]
          calc _ = 4 * 4 ^ ℓ * a * (M.choose (ℓ + 1) * (ℓ + 1)) := by ring
            _ = _ := by rw [h1]; ring
    _ ≤ 4 * 4 ^ ℓ * M.choose ℓ * ((b - a) * (ℓ + 1)) := by gcongr
    _ = 4 * (b - a) * (M.choose ℓ * 4 ^ ℓ) * (ℓ + 1) := by ring

/-- Summing a geometric bound `a f(ℓ+1) ≤ r f(ℓ)` with `r < a`. -/
theorem sum_le_of_ratio {f : ℕ → ℕ} {r m : ℕ} (hr : r < a)
    (h : ∀ i, a * f (m + i + 1) ≤ r * f (m + i)) (n : ℕ) :
    ∑ i ∈ range n, f (m + i) ≤ a * f m := by
  set s := ∑ i ∈ range n, f (m + i) with hs_def
  have key : a * s ≤ a * f m + r * s := by
    rcases n with _ | n
    · simp [s]
    · have hs : s = ∑ i ∈ range n, f (m + i + 1) + f m := by
        rw [hs_def, sum_range_succ' (fun i ↦ f (m + i))]
        simp only [add_zero, add_assoc]
      have hs' : ∑ i ∈ range n, f (m + i) ≤ s := by
        rw [hs_def, sum_range_succ]; exact Nat.le_add_right _ _
      have h3 : a * ∑ i ∈ range n, f (m + i + 1) ≤ r * ∑ i ∈ range n, f (m + i) := by
        rw [mul_sum, mul_sum]; exact sum_le_sum fun i _ ↦ h i
      calc a * s = a * f m + a * ∑ i ∈ range n, f (m + i + 1) := by rw [hs]; ring
        _ ≤ a * f m + r * s := Nat.add_le_add_left (h3.trans (Nat.mul_le_mul_left r hs')) _
  have : (r + 1) * s ≤ a * s := Nat.mul_le_mul_right s hr
  rw [add_mul, one_mul] at this
  omega

/-- `W_m = C(M,m) 4^m` at `m = ⌈aM/b⌉`. -/
def T (a b M : ℕ) : ℕ := M.choose (mw a b M) * 4 ^ mw a b M

/-- `S = I J = 2^{m-1} C(M,m) 2^m` at `m = ⌈aM/b⌉`. -/
def S (a b M : ℕ) : ℕ := 2 ^ (mw a b M - 1) * (M.choose (mw a b M) * 2 ^ mw a b M)

/-- `K = ⌊C(M-m, w)/2⌋` with `w = ⌊(M-m)/2⌋` and `m = ⌈aM/b⌉`. -/
def K (a b M : ℕ) : ℕ := (M - mw a b M).choose ((M - mw a b M) / 2) / 2

theorem Wge_eq_sum (M m : ℕ) :
    Wge M m = ∑ i ∈ range (M + 1 - m), M.choose (m + i) * 4 ^ (m + i) := by
  rw [Wge, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]

/-- The geometric bound `W_{≥m} ≤ a W_m`. -/
theorem Wge_le (hb : 0 < b) (hab : a < b) (h45 : 4 * b < 5 * a) (M : ℕ) :
    Wge M (mw a b M) ≤ a * T a b M := by
  rw [Wge_eq_sum, T]
  exact sum_le_of_ratio (f := fun ℓ ↦ M.choose ℓ * 4 ^ ℓ) (r := 4 * (b - a)) (by omega)
    (fun i ↦ mul_W_succ_le hb hab.le (by omega)) _

theorem choose_succ_le (hb : 0 < b) (hab : a < b) (M : ℕ) :
    (M + 1).choose (mw a b M) ≤ (b + 1) * M.choose (mw a b M) := by
  have h1 := sub_mul_lt hb hab.le M
  have h2 := mw_le hb hab.le M
  generalize mw a b M = m at *
  rcases m with _ | j
  · simp
  · rw [Nat.choose_succ_succ']
    have e : M - (j + 1) + 1 = M - j := by omega
    rw [e] at h1
    have hM : M ≤ (b - a) * M := Nat.le_mul_of_pos_left M (by omega)
    have hj : j + 1 ≤ b * (M - j) := by omega
    have key : M.choose j ≤ b * M.choose (j + 1) := by
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < M - j by omega)
      calc M.choose j * (M - j) = M.choose (j + 1) * (j + 1) :=
            (Nat.choose_succ_right_eq M j).symm
        _ ≤ M.choose (j + 1) * (b * (M - j)) := Nat.mul_le_mul_left _ hj
        _ = b * M.choose (j + 1) * (M - j) := by ring
    rw [add_mul, one_mul]
    omega

theorem choose_succ_succ_le {M m : ℕ} (h : M ≤ 2 * m) :
    (M + 1).choose (m + 1) ≤ 2 * M.choose m := by
  rw [Nat.choose_succ_succ']
  have key : M.choose (m + 1) ≤ M.choose m := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Consecutive values of `W_m` have bounded ratio. -/
theorem T_succ_le (hb : 0 < b) (hab : a < b) (h2 : b ≤ 2 * a) (M : ℕ) :
    T a b (M + 1) ≤ 8 * b * T a b M := by
  have hm := mw_le_mw_succ (a := a) (b := b) M
  have hm' := mw_succ_le hb hab.le M
  have h2m := le_two_mul_mw hb h2 M
  have hc := choose_succ_le hb hab M
  unfold T
  generalize mw a b M = m at *
  rcases (show mw a b (M + 1) = m ∨ mw a b (M + 1) = m + 1 by omega) with h | h
  · rw [h]
    calc (M + 1).choose m * 4 ^ m ≤ (b + 1) * M.choose m * 4 ^ m := Nat.mul_le_mul_right _ hc
      _ ≤ 8 * b * (M.choose m * 4 ^ m) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · rw [h]
    calc (M + 1).choose (m + 1) * 4 ^ (m + 1) ≤ 2 * M.choose m * 4 ^ (m + 1) :=
          Nat.mul_le_mul_right _ (choose_succ_succ_le h2m)
      _ = 8 * (M.choose m * 4 ^ m) := by ring
      _ ≤ 8 * b * (M.choose m * 4 ^ m) := by
          rw [mul_assoc 8 b]
          exact Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left _ hb)

theorem two_mul_S {M : ℕ} (hm : 1 ≤ mw a b M) : 2 * S a b M = T a b M := by
  unfold S T
  generalize mw a b M = m at *
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, show (4 : ℕ) = 2 * 2 by rfl, mul_pow]
  ring

theorem one_le_mw (hb : 0 < b) (h2 : b ≤ 2 * a) {M : ℕ} (hM : 1 ≤ M) : 1 ≤ mw a b M := by
  have := le_two_mul_mw hb h2 M
  omega

theorem S_succ_le (hb : 0 < b) (hab : a < b) (h2 : b ≤ 2 * a) {M : ℕ} (hM : 1 ≤ M) :
    S a b (M + 1) ≤ 8 * b * S a b M := by
  have e1 := two_mul_S (one_le_mw hb h2 (show 1 ≤ M + 1 by omega))
  have e2 := two_mul_S (one_le_mw hb h2 hM)
  have := T_succ_le hb hab h2 M
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 by norm_num)
  rw [e1]
  calc T a b (M + 1) ≤ 8 * b * T a b M := this
    _ = 2 * (8 * b * S a b M) := by rw [← e2]; ring

theorem le_two_mul_S (hb : 0 < b) (hab : a < b) (h2 : b ≤ 2 * a) (M : ℕ) :
    M ≤ 2 * S a b M := by
  have h1 := le_two_mul_mw hb h2 M
  have h3 : 0 < M.choose (mw a b M) := Nat.choose_pos (mw_le hb hab.le M)
  have h4 : 1 ≤ 2 ^ (mw a b M - 1) := Nat.one_le_two_pow
  have h5 := Nat.lt_two_pow_self (n := mw a b M)
  have h6 : 2 ^ mw a b M ≤ S a b M := by
    unfold S
    calc 2 ^ mw a b M = 1 * (1 * 2 ^ mw a b M) := by ring
      _ ≤ _ := Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ h3)
  omega

theorem T_le_five_pow (a b M : ℕ) : T a b M ≤ 5 ^ M := by
  unfold T
  have hm : mw a b M ≤ M ∨ M < mw a b M := le_or_gt _ _
  rcases hm with hm | hm
  · rw [show (5 : ℕ) = 4 + 1 by rfl, add_pow]
    calc M.choose (mw a b M) * 4 ^ mw a b M
          = 4 ^ mw a b M * 1 ^ (M - mw a b M) * M.choose (mw a b M) := by ring
      _ ≤ _ := single_le_sum (f := fun ℓ ↦ 4 ^ ℓ * 1 ^ (M - ℓ) * M.choose ℓ)
          (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))
  · simp [Nat.choose_eq_zero_of_lt hm]

/-- Given a sequence with bounded consecutive ratios beyond `M₀` that tends to infinity, any
`N ≥ 1` is covered by a value at most a constant times `N`. -/
theorem exists_le_le_mul {f : ℕ → ℕ} {M₀ c : ℕ} (hstep : ∀ M, M₀ ≤ M → f (M + 1) ≤ c * f M)
    (hunb : ∀ M, M ≤ 2 * f M) {N : ℕ} (hN : 0 < N) :
    ∃ M, M₀ ≤ M ∧ N ≤ f M ∧ f M ≤ (c + f M₀) * N := by
  have hex : ∃ M, M₀ ≤ M ∧ N ≤ f M :=
    ⟨M₀ + 2 * N, by omega, by have := hunb (M₀ + 2 * N); omega⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.find_spec hex).1 with h | h
  · rw [← h]
    calc f M₀ = f M₀ * 1 := (mul_one _).symm
      _ ≤ (c + f M₀) * N := Nat.mul_le_mul (Nat.le_add_left _ _) hN
  · obtain ⟨M', hM'⟩ : ∃ M', Nat.find hex = M' + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin := Nat.find_min hex (show M' < Nat.find hex by omega)
    have hM'0 : M₀ ≤ M' := by omega
    have hlt : f M' < N := by
      simp only [not_and, not_le] at hmin
      exact hmin hM'0
    rw [hM']
    calc f (M' + 1) ≤ c * f M' := hstep M' hM'0
      _ ≤ c * N := Nat.mul_le_mul_left c hlt.le
      _ ≤ (c + f M₀) * N := Nat.mul_le_mul_right N (Nat.le_add_right c _)

theorem three_mul_le_two_pow {m : ℕ} (hm : 5 ≤ m) : 3 * m ≤ 2 ^ (m - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 5 := ⟨m - 5, by omega⟩
  have := Nat.lt_two_pow_self (n := j)
  rw [show j + 5 - 1 = j + 4 by omega, pow_add]
  norm_num
  omega

/-- Support-size condition for `I = 2^{m-1}`. -/
theorem cond_I {M m : ℕ} (hM : M ≤ 2 * m) (hm : 5 ≤ m) :
    M.choose m * 2 ^ m * 2 ^ (2 ^ (m - 1)) ≤ 2 ^ (2 ^ m) := by
  have e : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 := three_mul_le_two_pow hm
  calc M.choose m * 2 ^ m * 2 ^ (2 ^ (m - 1)) ≤ 2 ^ (2 * m) * 2 ^ m * 2 ^ (2 ^ (m - 1)) := by
        gcongr
        exact (Nat.choose_le_two_pow M m).trans (Nat.pow_le_pow_right two_pos hM)
    _ = 2 ^ (3 * m + 2 ^ (m - 1)) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right two_pos (by omega)

/-- Support-size condition for `K = ⌊c/2⌋`. -/
theorem cond_K {M m c : ℕ} (hm : m ≤ M) (hK : 2 * M ≤ c / 2) :
    M.choose m * 2 ^ m * 2 ^ (c / 2) ≤ 2 ^ c := by
  calc M.choose m * 2 ^ m * 2 ^ (c / 2) ≤ 2 ^ M * 2 ^ M * 2 ^ (c / 2) := by
        gcongr
        exact Nat.choose_le_two_pow M m
    _ = 2 ^ (2 * M + c / 2) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ c := Nat.pow_le_pow_right two_pos (by omega)

/-- The width bound: if `N ≤ 5^M` and `2^{(α log₂ 5) M / 2} ≤ k`, then `⌊N^α⌋ ≤ k²`. -/
theorem floor_rpow_le {α : ℝ} (h0 : 0 ≤ α) {N M k : ℕ} (hN : N ≤ 5 ^ M)
    (hk : (2 : ℝ) ^ (α * Real.logb 2 5 * M / 2) ≤ k) : ⌊(N : ℝ) ^ α⌋₊ ≤ k * k := by
  apply Nat.floor_le_of_le
  have hy0 : 0 ≤ (2 : ℝ) ^ (α * Real.logb 2 5 * M / 2) := by positivity
  calc (N : ℝ) ^ α ≤ ((5 : ℝ) ^ M) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hN) h0
    _ = ((2 : ℝ) ^ (α * Real.logb 2 5 * M / 2)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        conv_lhs =>
          rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) (show (0 : ℝ) < 5 by norm_num)]
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        push_cast
        ring
    _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ hy0 hk 2
    _ = ((k * k : ℕ) : ℝ) := by push_cast; ring

/-- Eventually `2 M 2^{xM/2} ≤ K` when `x < 2 (1 - a/b)`: exponential growth of the central
binomial coefficient beats the polynomial losses. -/
theorem eventually_K (hb : 0 < b) (hab : a ≤ b) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x * b < 2 * ((b : ℝ) - a)) :
    ∀ᶠ M : ℕ in atTop, 2 * (M : ℝ) * (2 : ℝ) ^ (x * M / 2) ≤ K a b M := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  set δ := ((b : ℝ) - a) / b - x / 2 with hδ_def
  have hδ : 0 < δ := by
    rw [hδ_def, sub_pos, lt_div_iff₀ hbR]
    linarith
  have hr : (1 : ℝ) < 2 ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 hr
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 20 by norm_num)),
    eventually_ge_atTop 1] with M hM hM1
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  -- exponential beats quadratic
  have hpow : 20 * (M : ℝ) ^ 2 ≤ 2 ^ (δ * M) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hpos : (0 : ℝ) < (2 ^ δ) ^ M := by positivity
    rw [div_lt_iff₀ hpos] at hM
    linarith
  -- central binomial coefficient
  set n := M - mw a b M with hn_def
  have hn := sub_mul_lt hb hab M
  rw [← hn_def] at hn
  have hc := two_pow_le_succ_mul_choose_half n
  have hK : n.choose (n / 2) ≤ 2 * K a b M + 1 := by
    unfold K
    rw [← hn_def]
    omega
  have hnM : n ≤ M := Nat.sub_le _ _
  have hnR : ((b : ℝ) - a) / b * M ≤ n + 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hbR]
    have : ((b - a : ℕ) : ℝ) * M < b * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    push_cast [Nat.cast_sub hab] at this
    linarith
  have hcR : (2 : ℝ) ^ n ≤ (n + 1) * (2 * K a b M + 1) := by
    have h1 : ((2 ^ n : ℕ) : ℝ) ≤ (((n + 1) * (2 * K a b M + 1) : ℕ) : ℝ) := by
      exact_mod_cast hc.trans (Nat.mul_le_mul_left _ hK)
    push_cast at h1
    exact h1
  set y := (2 : ℝ) ^ (x * M / 2) with hy_def
  have hy1 : 1 ≤ y := Real.one_le_rpow (by norm_num) (by positivity)
  have hsplit : (2 : ℝ) ^ (((b : ℝ) - a) / b * M) = y * 2 ^ (δ * M) := by
    rw [hy_def, ← Real.rpow_add (by norm_num)]
    congr 1
    rw [hδ_def]
    ring
  have hnM' : (n : ℝ) ≤ M := by exact_mod_cast hnM
  have hK0 : (0 : ℝ) ≤ K a b M := Nat.cast_nonneg _
  have hmain : y * (20 * (M : ℝ) ^ 2) ≤ 4 * M * (2 * K a b M + 1) := by
    calc y * (20 * (M : ℝ) ^ 2) ≤ y * 2 ^ (δ * M) := by gcongr
      _ = (2 : ℝ) ^ (((b : ℝ) - a) / b * M) := hsplit.symm
      _ ≤ 2 ^ ((n : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hnR
      _ = 2 * 2 ^ n := by
          rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]
          ring
      _ ≤ 2 * ((n + 1) * (2 * K a b M + 1)) := by gcongr
      _ ≤ 2 * ((M + 1) * (2 * K a b M + 1)) := by gcongr
      _ ≤ 4 * M * (2 * K a b M + 1) := by nlinarith
  have h5 : 5 * M * y ≤ 2 * K a b M + 1 := by
    have h4M : (0 : ℝ) < 4 * M := by positivity
    refine le_of_mul_le_mul_left ?_ h4M
    nlinarith
  have hMy : 1 ≤ (M : ℝ) * y := one_le_mul_of_one_le_of_one_le hM1' hy1
  nlinarith

end ParamSel

theorem exists_params {α : ℝ} (h0 : 0 ≤ α) (hα : α < 2 / (5 * Real.logb 2 5)) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∃ M m w I K : ℕ,
      M.choose m * 2 ^ m * 2 ^ I ≤ 2 ^ (2 ^ m) ∧
      M.choose m * 2 ^ m * 2 ^ K ≤ 2 ^ ((M - m).choose w) ∧
      N ≤ I * (M.choose m * 2 ^ m) ∧
      ⌊(N : ℝ) ^ α⌋₊ ≤ K * K ∧
      Wge M m ≤ C * N := by
  -- the rate `a/b = (4k+1)/(5k)` with `k = n + 2` large enough
  have hL : 0 < Real.logb 2 5 := Real.logb_pos (by norm_num) (by norm_num)
  set x := α * Real.logb 2 5 with hx_def
  have hx0 : 0 ≤ x := mul_nonneg h0 hL.le
  have hx5 : 5 * x < 2 := by
    have := (lt_div_iff₀ (by positivity)).mp hα
    rw [hx_def]
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (2 - 5 * x))
  have hn' : 2 < (n : ℝ) * (2 - 5 * x) := (div_lt_iff₀ (by linarith)).mp hn
  set a := 4 * (n + 2) + 1 with ha
  set b := 5 * (n + 2) with hb
  have hb0 : 0 < b := by omega
  have hab : a < b := by omega
  have h45 : 4 * b < 5 * a := by omega
  have h2 : b ≤ 2 * a := by omega
  have hxb : x * (b : ℝ) < 2 * ((b : ℝ) - a) := by
    rw [ha, hb]
    push_cast
    nlinarith
  -- from `M₀` on, the support-size and width conditions hold
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((ParamSel.eventually_K hb0 hab.le hx0 hxb).and (eventually_ge_atTop 10))
  refine ⟨2 * a * (8 * b + ParamSel.S a b M₀), fun N hN ↦ ?_⟩
  obtain ⟨M, hM0, hNS, hSN⟩ := ParamSel.exists_le_le_mul (f := ParamSel.S a b) (c := 8 * b)
    (fun M hM ↦ ParamSel.S_succ_le hb0 hab h2 (by have := (hM₀ M hM).2; omega))
    (ParamSel.le_two_mul_S hb0 hab h2) hN
  obtain ⟨hKM, hM10⟩ := hM₀ M hM0
  have hm2 := ParamSel.le_two_mul_mw hb0 h2 M
  have hmM := ParamSel.mw_le hb0 hab.le M
  have hy1 : (1 : ℝ) ≤ 2 ^ (x * M / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hKM' : 2 * M ≤ ParamSel.K a b M := by
    have : (2 * M : ℝ) ≤ ParamSel.K a b M := by nlinarith
    exact_mod_cast this
  have h2S := ParamSel.two_mul_S (ParamSel.one_le_mw hb0 h2 (show 1 ≤ M by omega))
  refine ⟨M, ParamSel.mw a b M, (M - ParamSel.mw a b M) / 2, 2 ^ (ParamSel.mw a b M - 1),
    ParamSel.K a b M, ParamSel.cond_I hm2 (by omega),
    ParamSel.cond_K (c := (M - ParamSel.mw a b M).choose ((M - ParamSel.mw a b M) / 2)) hmM hKM',
    hNS, ?_, ?_⟩
  · refine ParamSel.floor_rpow_le (M := M) h0 ?_ ?_
    · have := ParamSel.T_le_five_pow a b M
      omega
    · nlinarith
  · calc Wge M (ParamSel.mw a b M) ≤ a * ParamSel.T a b M := ParamSel.Wge_le hb0 hab h45 M
      _ = 2 * a * ParamSel.S a b M := by rw [← h2S]; ring
      _ ≤ 2 * a * ((8 * b + ParamSel.S a b M₀) * N) := Nat.mul_le_mul_left _ hSN
      _ = 2 * a * (8 * b + ParamSel.S a b M₀) * N := by ring

end ThinMatMul
