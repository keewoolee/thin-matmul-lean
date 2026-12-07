module

public import Mathlib

/-!
# Binary vectors in a subspace

Odlyzko's bound: a subspace `V` of `F^σ` contains at most `2^{dim V}` vectors with all
coordinates in `{0, 1}`, over every field `F`.
-/

@[expose] public section

namespace ThinMatMul

/-- A `{0,1}`-vector, as a vector over `F`. -/
def boolVec (F : Type*) [Zero F] [One F] {σ : Type*} (b : σ → Bool) : σ → F :=
  fun s ↦ if b s then 1 else 0

theorem boolVec_injective (F : Type*) [Field F] {σ : Type*} :
    Function.Injective (boolVec F (σ := σ)) := by
  intro b b' h
  funext s
  have := congrFun h s
  simp only [boolVec] at this
  cases hb : b s <;> cases hb' : b' s <;> simp_all

/-- The proof picks coordinates `a k` whose coordinate functionals form a basis of the span of
all coordinate functionals on `V`; there are at most `dim V` of them, and a vector of `V` is
determined by its values there. -/
theorem card_boolVec_mem_le {F : Type*} [Field F] {σ : Type*} [Finite σ]
    (V : Submodule F (σ → F)) :
    Nat.card {b : σ → Bool // boolVec F b ∈ V} ≤ 2 ^ Module.finrank F V := by
  let φ : σ → Module.Dual F V := fun s ↦ (LinearMap.proj s).comp V.subtype
  obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' F φ
  have : Finite κ := hli.finite
  have hκ : Nat.card κ ≤ Module.finrank F V := by
    have := Fintype.ofFinite κ
    rw [Nat.card_eq_fintype_card, ← Subspace.dual_finrank_eq]
    exact hli.fintype_card_le_finrank
  calc Nat.card {b : σ → Bool // boolVec F b ∈ V}
      ≤ Nat.card (κ → Bool) := by
        refine Nat.card_le_card_of_injective (fun b k ↦ b.val (a k)) ?_
        rintro ⟨b, hb⟩ ⟨b', hb'⟩ h
        have h' : ∀ k, b (a k) = b' (a k) := fun k ↦ congrFun h k
        let w : V := ⟨boolVec F b - boolVec F b', V.sub_mem hb hb'⟩
        have hle : Submodule.span F (Set.range (φ ∘ a)) ≤
            LinearMap.ker (Module.Dual.eval F V w) := by
          rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          simp [φ, w, boolVec, h' k]
        have hw : ∀ s, boolVec F b s = boolVec F b' s := by
          intro s
          have hs : φ s ∈ Submodule.span F (Set.range (φ ∘ a)) :=
            hspan ▸ Submodule.subset_span ⟨s, rfl⟩
          simpa [φ, w, sub_eq_zero] using hle hs
        exact Subtype.ext (boolVec_injective F (funext hw))
    _ = 2 ^ Nat.card κ := by rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]
    _ ≤ 2 ^ Module.finrank F V := Nat.pow_le_pow_right (by norm_num) hκ

end ThinMatMul
