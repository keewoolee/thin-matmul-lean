# Lean formalization: Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

This repository contains a Lean 4 formalization of the rank bounds in the main theorem of the
paper "Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication" by Keewoo Lee,
arXiv:2612.07975 (https://arxiv.org/abs/2612.07975).

## The theorem

Fix `0 ≤ α < α₀ = 2 / (5 log₂ 5)`. There is a constant `C` such that, for every field `F` and
every positive integer `N`, the bilinear rank of multiplying an `N × N` matrix by an
`N × ⌊N^α⌋` matrix over `F` lies between `N²` and `C N²`.

In Lean (`ThinMatMul/Main.lean`):

```lean
theorem main_theorem {α : ℝ} (h0 : 0 ≤ α) (hα : α < 2 / (5 * Real.logb 2 5)) :
    ∃ C : ℕ, ∀ (F : Type u) [Field F] (N : ℕ), 0 < N →
      N ^ 2 ≤ tensorRank (matMulTensor F N N ⌊(N : ℝ) ^ α⌋₊) ∧
      tensorRank (matMulTensor F N N ⌊(N : ℝ) ^ α⌋₊) ≤ C * N ^ 2
```

The paper's theorem also states that a bilinear formula achieving the upper bound can be
constructed in `poly_α(N, log(2 + p))` bit operations. That running-time claim is not
formalized here.

## What to read to trust the result

Lean checks every proof. To trust the result, it is enough to read the definitions in
`ThinMatMul/Defs.lean` and the statement of `main_theorem` above.

- `HasRankLE T R`: the tensor `T` is a sum of `R` rank-one terms. A three-way tensor is a
  function `T : α → β → γ → F` listing the coefficient of `a_a b_b c_c` in a trilinear form,
  and the decomposition is an identity of coefficients. This is the polynomial identity of the
  paper, so it is meaningful over every field, finite fields included.
- `tensorRank T`: the least such `R`.
- `mmT F ι κ μ`: the matrix multiplication tensor `tr(ABC)` with row, inner and column index
  types `ι`, `κ`, `μ`. `matMulTensor F I J K` is `⟨I, J, K⟩`, the product of an `I × J` and a
  `J × K` matrix.

The proof uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). It uses
no `sorry` and no `native_decide`. To check:

```lean
#print axioms ThinMatMul.main_theorem
```

## Proof layout

| File | Content |
| --- | --- |
| `Defs.lean` | Bilinear rank and matrix multiplication tensors |
| `RankAlgebra.lean` | Closure properties of rank decompositions: restriction to smaller dimensions, tensor products, and `⟨I,J,K⟩ ⊗ ⟨J,I,K⟩ ≅ ⟨IJ,IJ,K²⟩` |
| `LowerBound.lean` | `N² ≤ R(⟨N,N,K⟩)` for `K ≥ 1` |
| `Counting.lean` | Hamming weights, `W_{≥m} = ∑_{ℓ=m}^{M} C(M,ℓ) 4^ℓ`, and `2^n ≤ (n+1) C(n,⌊n/2⌋)` |
| `Schoenhage.lean` | Schönhage's identity at `x = 1`: after restricting the inner index to weight `m` and the column index to weight `w`, the `M`-th tensor power of the five-term formula equals that of `T = tr(A₀B₀C₀)`, and at most `W_{≥m}` of its terms are nonzero |
| `Odlyzko.lean` | A `d`-dimensional subspace of `F^n` contains at most `2^d` vectors with entries in `{0,1}` |
| `Extraction.lean` | Dense extraction over any field: if every column of `A` has at least `I + log J` free entries and every row of `B` has at least `K + log J`, a decomposition of the sparse product gives one of `⟨I,J,K⟩` with the same number of terms |
| `FixedParams.lean` | `R(⟨I, C(M,m) 2^m, K⟩) ≤ W_{≥m}` whenever `C(M,m) 2^m · 2^I ≤ 2^{2^m}` and `C(M,m) 2^m · 2^K ≤ 2^{C(M-m,w)}` |
| `Asymptotics.lean` | Choice of `M, m, w, I, K` for each `N` |
| `Main.lean` | The main theorem |

The `{0,1}` encoding matrices for dense extraction are shown to exist by counting (a union
bound over the supports) rather than by the method of conditional expectations. The latter
only matters for the running time, which is not formalized.

## Building

Install Lean with `elan` (https://github.com/leanprover/elan), then run

```bash
lake exe cache get
lake build
```

The Lean and Mathlib versions are fixed in `lean-toolchain` and `lake-manifest.json`.

## License

Apache 2.0. See `LICENSE`.
