module

public import ThinMatMul.Defs

/-!
# Algebra of rank decompositions

Basic closure properties of `HasRankLE`: monotonicity, decompositions indexed by a finset,
reindexing, linear pushforward, tensor products, and the consequences for matrix multiplication
tensors used in the paper (restriction to smaller dimensions, the transpose identity, products,
and symmetrization `⟨I,J,K⟩ ⊗ ⟨J,I,K⟩ ≅ ⟨IJ,IJ,K²⟩`).

We also define `mmTpat`, the matrix multiplication tensor with prescribed zero patterns in the
two inputs.
-/

@[expose] public section

namespace ThinMatMul

open Finset

variable {F : Type*} [CommRing F]
variable {α β γ α' β' γ' : Type*}

/-! ## General decompositions -/

theorem HasRankLE.mono {T : α → β → γ → F} {R R' : ℕ} (h : HasRankLE T R) (hR : R ≤ R') :
    HasRankLE T R' := by
  obtain ⟨u, v, w, h⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hR
  refine ⟨Fin.append u (fun _ ↦ 0), Fin.append v (fun _ ↦ 0), Fin.append w (fun _ ↦ 0), ?_⟩
  intro a b c
  simp [Fin.sum_univ_add, h]

/-- A decomposition indexed by a finset gives a rank bound equal to its cardinality. -/
theorem hasRankLE_of_finset {ι : Type*} (s : Finset ι) (u : ι → α → F) (v : ι → β → F)
    (w : ι → γ → F) {T : α → β → γ → F}
    (hT : ∀ a b c, T a b c = ∑ r ∈ s, u r a * v r b * w r c) :
    HasRankLE T s.card := by
  refine ⟨fun r ↦ u (s.equivFin.symm r).val, fun r ↦ v (s.equivFin.symm r).val,
    fun r ↦ w (s.equivFin.symm r).val, fun a b c ↦ ?_⟩
  rw [hT a b c, ← Finset.sum_coe_sort s]
  exact Fintype.sum_equiv s.equivFin _ _ (fun x ↦ by simp)

/-- Substituting variables (reindexing each factor along an arbitrary map). -/
theorem HasRankLE.comp {T : α → β → γ → F} {R : ℕ} (h : HasRankLE T R) (f : α' → α)
    (g : β' → β) (k : γ' → γ) :
    HasRankLE (fun a b c ↦ T (f a) (g b) (k c)) R := by
  obtain ⟨u, v, w, h⟩ := h
  exact ⟨fun r a ↦ u r (f a), fun r b ↦ v r (g b), fun r c ↦ w r (k c), fun a b c ↦ h _ _ _⟩

/-- Applying linear maps to the three factors. -/
theorem HasRankLE.linear [Fintype α] [Fintype β] [Fintype γ] {T : α → β → γ → F} {R : ℕ}
    (h : HasRankLE T R) (P : α' → α → F) (Q : β' → β → F) (S : γ' → γ → F) :
    HasRankLE (fun x y z ↦ ∑ a, ∑ b, ∑ c, P x a * Q y b * S z c * T a b c) R := by
  obtain ⟨u, v, w, h⟩ := h
  refine ⟨fun r x ↦ ∑ a, P x a * u r a, fun r y ↦ ∑ b, Q y b * v r b,
    fun r z ↦ ∑ c, S z c * w r c, fun x y z ↦ ?_⟩
  simp only [h, Finset.mul_sum, Finset.sum_mul]
  -- bring both sides to the summation order `r, c, b, a`
  simp_rw [Finset.sum_comm (t := (Finset.univ : Finset α)),
    Finset.sum_comm (t := (Finset.univ : Finset β)),
    Finset.sum_comm (t := (Finset.univ : Finset γ)),
    Finset.sum_comm (t := (Finset.univ : Finset (Fin R)))]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Tensor product of two decompositions. -/
theorem HasRankLE.tensor {T : α → β → γ → F} {T' : α' → β' → γ' → F} {R R' : ℕ}
    (h : HasRankLE T R) (h' : HasRankLE T' R') :
    HasRankLE (fun (a : α × α') (b : β × β') (c : γ × γ') ↦ T a.1 b.1 c.1 * T' a.2 b.2 c.2)
      (R * R') := by
  obtain ⟨u, v, w, h⟩ := h
  obtain ⟨u', v', w', h'⟩ := h'
  have := hasRankLE_of_finset (Finset.univ : Finset (Fin R × Fin R'))
    (fun r a ↦ u r.1 a.1 * u' r.2 a.2) (fun r b ↦ v r.1 b.1 * v' r.2 b.2)
    (fun r c ↦ w r.1 c.1 * w' r.2 c.2)
    (T := fun (a : α × α') (b : β × β') (c : γ × γ') ↦ T a.1 b.1 c.1 * T' a.2 b.2 c.2)
    (fun a b c ↦ by
      rw [h, h', Finset.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  simpa using this

/-- Exchanging the second and third factors. -/
theorem HasRankLE.swap₂₃ {T : α → β → γ → F} {R : ℕ} (h : HasRankLE T R) :
    HasRankLE (fun a c b ↦ T a b c) R := by
  obtain ⟨u, v, w, h⟩ := h
  exact ⟨u, w, v, fun a c b ↦
    (h a b c).trans (Finset.sum_congr rfl fun r _ ↦ mul_right_comm _ _ _)⟩

theorem tensorRank_le {T : α → β → γ → F} {R : ℕ} (h : HasRankLE T R) : tensorRank T ≤ R :=
  Nat.sInf_le h

/-- Every tensor over finite index types has a (trivial) finite decomposition. -/
theorem hasRankLE_card [Fintype α] [Fintype β] [Fintype γ] (T : α → β → γ → F) :
    HasRankLE T (Fintype.card (α × β × γ)) := by
  classical
  have := hasRankLE_of_finset (Finset.univ : Finset (α × β × γ))
    (fun x a ↦ if a = x.1 then T x.1 x.2.1 x.2.2 else 0) (fun x b ↦ if b = x.2.1 then 1 else 0)
    (fun x c ↦ if c = x.2.2 then 1 else 0) (T := T)
    (fun a b c ↦ by simp [Fintype.sum_prod_type, mul_ite])
  simpa using this

theorem le_tensorRank [Finite α] [Finite β] [Finite γ] {T : α → β → γ → F} {n : ℕ}
    (h : ∀ R, HasRankLE T R → n ≤ R) : n ≤ tensorRank T := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite γ
  exact h _ (Nat.sInf_mem (s := {R | HasRankLE T R}) ⟨_, hasRankLE_card T⟩)

/-! ## Matrix multiplication tensors -/

variable {ι κ μ ι' κ' μ' : Type*}
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
variable [DecidableEq ι'] [DecidableEq κ'] [DecidableEq μ']

/-- Restricting `⟨ι, κ, μ⟩` to sub-index sets (injective maps). -/
theorem HasRankLE.mmT_comp {R : ℕ} (h : HasRankLE (mmT F ι κ μ) R) {f : ι' → ι} {g : κ' → κ}
    {k : μ' → μ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hk : Function.Injective k) :
    HasRankLE (mmT F ι' κ' μ') R := by
  have e : (mmT F ι' κ' μ' : _ → _ → _ → F) = fun a b c ↦
      mmT F ι κ μ (Prod.map f g a) (Prod.map g k b) (Prod.map k f c) := by
    funext a b c
    simp [mmT, hf.eq_iff, hg.eq_iff, hk.eq_iff]
  rw [e]
  exact h.comp _ _ _

/-- The transpose identity `tr(XYZ) = tr(Xᵀ Zᵀ Yᵀ)`: `⟨I,J,K⟩` and `⟨J,I,K⟩` have equal rank. -/
theorem HasRankLE.mmT_transpose {R : ℕ} (h : HasRankLE (mmT F ι κ μ) R) :
    HasRankLE (mmT F κ ι μ) R := by
  have e : (mmT F κ ι μ : _ → _ → _ → F) = fun a b c ↦ mmT F ι κ μ a.swap c.swap b.swap := by
    funext a b c
    simp only [mmT, Prod.fst_swap, Prod.snd_swap]
    refine if_congr ?_ rfl rfl
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h3.symm, h2.symm, h1.symm⟩
  rw [e]
  exact h.swap₂₃.comp Prod.swap Prod.swap Prod.swap

/-- `⟨ι,κ,μ⟩ ⊗ ⟨ι',κ',μ'⟩ ≅ ⟨ι×ι', κ×κ', μ×μ'⟩`. -/
theorem HasRankLE.mmT_prod {R R' : ℕ} (h : HasRankLE (mmT F ι κ μ) R)
    (h' : HasRankLE (mmT F ι' κ' μ') R') :
    HasRankLE (mmT F (ι × ι') (κ × κ') (μ × μ')) (R * R') := by
  have e : (mmT F (ι × ι') (κ × κ') (μ × μ') : _ → _ → _ → F) =
      fun (a : (ι × ι') × (κ × κ')) (b : (κ × κ') × (μ × μ')) (c : (μ × μ') × (ι × ι')) ↦
      mmT F ι κ μ (a.1.1, a.2.1) (b.1.1, b.2.1) (c.1.1, c.2.1) *
        mmT F ι' κ' μ' (a.1.2, a.2.2) (b.1.2, b.2.2) (c.1.2, c.2.2) := by
    funext a b c
    simp only [mmT, ite_zero_mul_ite_zero, mul_one, Prod.ext_iff]
    refine if_congr ?_ rfl rfl
    tauto
  rw [e]
  exact (h.tensor h').comp (fun (a : (ι × ι') × (κ × κ')) ↦ ((a.1.1, a.2.1), (a.1.2, a.2.2)))
    (fun (b : (κ × κ') × (μ × μ')) ↦ ((b.1.1, b.2.1), (b.1.2, b.2.2)))
    (fun (c : (μ × μ') × (ι × ι')) ↦ ((c.1.1, c.2.1), (c.1.2, c.2.2)))

/-- Zero padding: a decomposition of `⟨I,J,K⟩` restricts to every smaller shape. -/
theorem HasRankLE.matMulTensor_le {I J K I' J' K' R : ℕ}
    (h : HasRankLE (matMulTensor F I J K) R) (hI : I' ≤ I) (hJ : J' ≤ J) (hK : K' ≤ K) :
    HasRankLE (matMulTensor F I' J' K') R :=
  h.mmT_comp (Fin.castLE_injective hI) (Fin.castLE_injective hJ) (Fin.castLE_injective hK)

/-- Symmetrization: `⟨I,J,K⟩ ⊗ ⟨J,I,K⟩ ≅ ⟨IJ, IJ, K²⟩`. -/
theorem HasRankLE.matMulTensor_symmetrize {I J K R : ℕ} (h : HasRankLE (matMulTensor F I J K) R) :
    HasRankLE (matMulTensor F (I * J) (I * J) (K * K)) (R * R) :=
  (h.mmT_prod h.mmT_transpose).mmT_comp finProdFinEquiv.symm.injective
    (Prod.swap_injective.comp finProdFinEquiv.symm.injective) finProdFinEquiv.symm.injective

/-! ## Matrix multiplication with zero patterns -/

/-- The product of `A ∈ F^{ι × κ}` and `B ∈ F^{κ × μ}` where column `j` of `A` is free only in
the rows `SA j` and row `j` of `B` is free only in the columns `SB j` (all other entries are
zero): the coefficient of `a_{ij} b_{j'k} c_{k'i'}` in `tr(ABC)`. -/
def mmTpat (F : Type*) [CommRing F] {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ]
    [DecidableEq μ] (SA : κ → Finset ι) (SB : κ → Finset μ) : ι × κ → κ × μ → μ × ι → F :=
  fun a b c ↦ if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 ∧ a.1 ∈ SA a.2 ∧ b.2 ∈ SB b.1 then 1 else 0

end ThinMatMul
