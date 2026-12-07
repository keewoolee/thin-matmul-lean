module

public import ThinMatMul.LowerBound
public import ThinMatMul.FixedParams
public import ThinMatMul.Asymptotics

/-!
# Main theorem (rank bounds)

Fix `0 ≤ α < α₀ = 2 / (5 log₂ 5)`. There is a constant `C` such that, for every field `F` and
every positive integer `N`, multiplying an `N × N` matrix by an `N × ⌊N^α⌋` matrix has
bilinear rank between `N²` and `C N²`.
-/

@[expose] public section

namespace ThinMatMul

universe u

theorem main_theorem {α : ℝ} (h0 : 0 ≤ α) (hα : α < 2 / (5 * Real.logb 2 5)) :
    ∃ C : ℕ, ∀ (F : Type u) [Field F] (N : ℕ), 0 < N →
      N ^ 2 ≤ tensorRank (matMulTensor F N N ⌊(N : ℝ) ^ α⌋₊) ∧
      tensorRank (matMulTensor F N N ⌊(N : ℝ) ^ α⌋₊) ≤ C * N ^ 2 := by
  obtain ⟨C, hC⟩ := exists_params h0 hα
  refine ⟨C ^ 2, fun F _ N hN ↦ ⟨?_, ?_⟩⟩
  · -- `⌊N^α⌋ ≥ 1`, so the lower bound applies.
    apply sq_le_tensorRank_matMulTensor
    rw [Nat.floor_pos]
    exact Real.one_le_rpow (by exact_mod_cast hN) h0
  · obtain ⟨M, m, w, I, K, h1, h2, hN', hK, hW⟩ := hC N hN
    have hfix := (hasRankLE_fixed F h1 h2).matMulTensor_symmetrize
    have hpad := hfix.matMulTensor_le hN' hN' hK
    calc tensorRank (matMulTensor F N N ⌊(N : ℝ) ^ α⌋₊) ≤ Wge M m * Wge M m :=
          tensorRank_le hpad
      _ ≤ (C * N) * (C * N) := Nat.mul_le_mul hW hW
      _ = C ^ 2 * N ^ 2 := by ring

end ThinMatMul
