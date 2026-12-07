module

public import ThinMatMul.RankAlgebra
public import ThinMatMul.Odlyzko

/-!
# Extracting a dense product over any field

Given zero patterns for `A ∈ F^{ι × κ}` and `B ∈ F^{κ × μ}` in which every column of `A` has
at least `I + log |κ|` free entries and every row of `B` has at least `K + log |κ|` free
entries, a decomposition of the sparse product gives a decomposition of the dense product
`⟨I, |κ|, K⟩` with the same number of terms.

`exists_binary_spanning` gives a `{0,1}`-matrix `A'` whose columns indexed by each support
span `F^I`. It is proved by choosing the rows one at a time and counting, with
`card_boolVec_mem_le`. `HasRankLE.extract` then encodes each column of the dense input `X` in
the free entries of the matching column of `A`, so that `X = A' A`, and likewise for `B`.
-/

@[expose] public section

namespace ThinMatMul

open Finset

/-- At most `2^{r + |ι| - |s|}` binary rows `v : ι → Bool` restrict on `s` to a vector of a
subspace `W` of dimension at most `r`. -/
theorem card_filter_boolVec_restrict_mem_le (F : Type*) [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s : Finset ι) (W : Submodule F (s → F)) [DecidablePred (· ∈ W)] {r : ℕ}
    (hW : Module.finrank F W ≤ r) :
    #{v : ι → Bool | boolVec F (fun i : s ↦ v i) ∈ W} * 2 ^ #s ≤
      2 ^ r * 2 ^ Fintype.card ι := by
  have hle : #{v : ι → Bool | boolVec F (fun i : s ↦ v i) ∈ W} ≤
      2 ^ r * 2 ^ (Fintype.card ι - #s) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    calc Nat.card {v : ι → Bool // boolVec F (fun i : s ↦ v i) ∈ W}
        ≤ Nat.card ({b : s → Bool // boolVec F b ∈ W} × ((sᶜ : Finset ι) → Bool)) := by
          refine Nat.card_le_card_of_injective
            (fun v ↦ (⟨fun i : s ↦ v.val i, v.property⟩, fun i ↦ v.val i)) ?_
          rintro ⟨v, hv⟩ ⟨v', hv'⟩ h
          simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
          refine Subtype.ext (funext fun i ↦ ?_)
          by_cases hi : i ∈ s
          · exact congrFun h.1 ⟨i, hi⟩
          · exact congrFun h.2 ⟨i, Finset.mem_compl.2 hi⟩
      _ ≤ 2 ^ r * 2 ^ (Fintype.card ι - #s) := by
          rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
            Fintype.card_bool, Nat.card_eq_fintype_card (α := (sᶜ : Finset ι)),
            Fintype.card_coe, Finset.card_compl]
          exact Nat.mul_le_mul_right _
            ((card_boolVec_mem_le W).trans (Nat.pow_le_pow_right (by norm_num) hW))
  calc #{v : ι → Bool | boolVec F (fun i : s ↦ v i) ∈ W} * 2 ^ #s
      ≤ 2 ^ r * 2 ^ (Fintype.card ι - #s) * 2 ^ #s := Nat.mul_le_mul_right _ hle
    _ = 2 ^ r * 2 ^ Fintype.card ι := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.card_le_univ s)]

/-- One step of the greedy construction: a binary row avoiding the span of the previous rows on
every support. -/
theorem exists_boolVec_notMem_span (F : Type*) [Field F] {ι κ : Type*} [Finite ι] [Fintype κ]
    (S : κ → Finset ι) {r : ℕ} (rows : Fin r → ι → Bool)
    (hS : ∀ j, Fintype.card κ * 2 ^ (r + 1) ≤ 2 ^ (S j).card) :
    ∃ v : ι → Bool, ∀ j, boolVec F (fun i : S j ↦ v i) ∉
      Submodule.span F (Set.range fun p ↦ boolVec F (fun i : S j ↦ rows p i)) := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨fun _ ↦ false, fun j ↦ isEmptyElim j⟩
  set W : (j : κ) → Submodule F (S j → F) := fun j ↦
    Submodule.span F (Set.range fun p ↦ boolVec F (fun i : S j ↦ rows p i)) with hW
  set bad : κ → Finset (ι → Bool) := fun j ↦ {v | boolVec F (fun i : S j ↦ v i) ∈ W j}
  have hbad : ∀ j, 2 * Fintype.card κ * #(bad j) ≤ 2 ^ Fintype.card ι := by
    intro j
    have h1 := card_filter_boolVec_restrict_mem_le F (S j) (W j) (r := r)
      ((finrank_range_le_card _).trans (Fintype.card_fin r).le)
    have h2 := hS j
    rw [pow_succ, ← mul_assoc] at h2
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos two_pos (S j).card)
    calc 2 * Fintype.card κ * #(bad j) * 2 ^ #(S j)
        = 2 * Fintype.card κ * (#(bad j) * 2 ^ #(S j)) := by ring
      _ ≤ 2 * Fintype.card κ * (2 ^ r * 2 ^ Fintype.card ι) := Nat.mul_le_mul_left _ h1
      _ = Fintype.card κ * 2 ^ r * 2 * 2 ^ Fintype.card ι := by ring
      _ ≤ 2 ^ #(S j) * 2 ^ Fintype.card ι := Nat.mul_le_mul_right _ h2
      _ = 2 ^ Fintype.card ι * 2 ^ #(S j) := by ring
  have hlt : #(univ.biUnion bad) < #(univ : Finset (ι → Bool)) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    have hK : 0 < Fintype.card κ := Fintype.card_pos
    have hsum : 2 * ∑ j, #(bad j) ≤ 2 ^ Fintype.card ι := by
      refine Nat.le_of_mul_le_mul_left ?_ hK
      calc Fintype.card κ * (2 * ∑ j, #(bad j)) = ∑ j, 2 * Fintype.card κ * #(bad j) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ _j : κ, 2 ^ Fintype.card ι := Finset.sum_le_sum fun j _ ↦ hbad j
        _ = Fintype.card κ * 2 ^ Fintype.card ι := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hpos : 0 < 2 ^ Fintype.card ι := pow_pos two_pos _
    calc #(univ.biUnion bad) ≤ ∑ j, #(bad j) := Finset.card_biUnion_le
      _ < 2 ^ Fintype.card ι := by omega
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨v, fun j hj ↦ hv ?_⟩
  exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩

theorem exists_binary_spanning (F : Type*) [Field F] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : κ → Finset ι) (I : ℕ)
    (hS : ∀ j, Fintype.card κ * 2 ^ I ≤ 2 ^ (S j).card) :
    ∃ A' : Fin I → ι → F, (∀ p i, A' p i = 0 ∨ A' p i = 1) ∧
      ∀ j, ∀ x : Fin I → F, ∃ e : ι → F, (∀ i ∉ S j, e i = 0) ∧ ∀ p, ∑ i, A' p i * e i = x p := by
  have key : ∀ r ≤ I, ∃ rows : Fin r → ι → Bool, ∀ j,
      LinearIndependent F (fun p ↦ boolVec F (fun i : S j ↦ rows p i)) := by
    intro r
    induction r with
    | zero => exact fun _ ↦ ⟨Fin.elim0, fun _ ↦ linearIndependent_empty_type⟩
    | succ r ih =>
      intro hr
      obtain ⟨rows, hrows⟩ := ih (by omega)
      obtain ⟨v, hv⟩ := exists_boolVec_notMem_span F S rows fun j ↦
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hr)).trans (hS j)
      let rows' : Fin (r + 1) → ι → Bool := Fin.cons v rows
      refine ⟨rows', fun j ↦ ?_⟩
      have hcons : (fun p ↦ boolVec F (fun i : S j ↦ rows' p i)) =
          Fin.cons (boolVec F (fun i : S j ↦ v i)) fun p ↦ boolVec F (fun i : S j ↦ rows p i) := by
        funext p
        cases p using Fin.cases <;> simp [rows']
      rw [hcons]
      exact (hrows j).finCons (hv j)
  obtain ⟨rows, hrows⟩ := key I le_rfl
  refine ⟨fun p ↦ boolVec F (rows p), fun p i ↦ ?_, fun j x ↦ ?_⟩
  · cases rows p i <;> simp [boolVec]
  · let M : Matrix (Fin I) (S j) F := Matrix.of fun p ↦ boolVec F (fun i : S j ↦ rows p i)
    have hM : LinearIndependent F M.row := hrows j
    obtain ⟨y, hy⟩ := hM.mulVec_surjective x
    classical
    refine ⟨fun i ↦ if h : i ∈ S j then y ⟨i, h⟩ else 0, fun i hi ↦ by simp [hi], fun p ↦ ?_⟩
    rw [← hy, ← Finset.sum_subset (Finset.subset_univ (S j)) fun i _ hi ↦ by simp [hi],
      ← Finset.sum_coe_sort]
    simp [Matrix.mulVec, dotProduct, M, boolVec]

/-- Contracting against `mmTpat` with weights that vanish off the two zero patterns. -/
theorem sum_mul_mmTpat {F : Type*} [CommRing F] {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (SA : κ → Finset ι)
    (SB : κ → Finset μ) (f : ι × κ → κ × μ → μ × ι → F)
    (hA : ∀ i j b c, i ∉ SA j → f (i, j) b c = 0) (hB : ∀ a j k c, k ∉ SB j → f a (j, k) c = 0) :
    ∑ a, ∑ b, ∑ c, f a b c * mmTpat F SA SB a b c = ∑ i, ∑ j, ∑ k, f (i, j) (j, k) (k, i) := by
  simp only [Fintype.sum_prod_type, mmTpat, ite_and, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hi
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rfl
    · exact (hB _ _ _ _ hk).symm
  · exact (Finset.sum_eq_zero fun k _ ↦ hA _ _ _ _ hi).symm

theorem HasRankLE.extract {F : Type*} [Field F] {ι κ μ : Type*} [Finite ι] [Fintype κ]
    [Finite μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    {SA : κ → Finset ι} {SB : κ → Finset μ} {I K R : ℕ}
    (hA : ∀ j, Fintype.card κ * 2 ^ I ≤ 2 ^ (SA j).card)
    (hB : ∀ j, Fintype.card κ * 2 ^ K ≤ 2 ^ (SB j).card)
    (h : HasRankLE (mmTpat F SA SB) R) :
    HasRankLE (mmT F (Fin I) κ (Fin K)) R := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite μ
  obtain ⟨A', -, hA'⟩ := exists_binary_spanning F SA I hA
  obtain ⟨B', -, hB'⟩ := exists_binary_spanning F SB K hB
  choose eA heA0 heA using fun q (p : Fin I) ↦ hA' q (fun p' ↦ if p' = p then 1 else 0)
  choose eB heB0 heB using fun q (r : Fin K) ↦ hB' q (fun r' ↦ if r' = r then 1 else 0)
  have h' := h.linear (fun (x : Fin I × κ) (a : ι × κ) ↦ if a.2 = x.2 then eA x.2 x.1 a.1 else 0)
    (fun (y : κ × Fin K) (b : κ × μ) ↦ if b.1 = y.1 then eB y.1 y.2 b.2 else 0)
    (fun (z : Fin K × Fin I) (c : μ × ι) ↦ B' z.1 c.1 * A' z.2 c.2)
  convert h' using 1
  funext x y z
  obtain ⟨p, q⟩ := x
  obtain ⟨q', r⟩ := y
  obtain ⟨r', p'⟩ := z
  symm
  refine (sum_mul_mmTpat SA SB _ ?_ ?_).trans ?_
  · intro i j b c hi
    dsimp only
    by_cases h1 : j = q
    · subst h1
      simp [heA0 _ _ _ hi]
    · simp [h1]
  · intro a j k c hk
    dsimp only
    by_cases h1 : j = q'
    · subst h1
      simp [heB0 _ _ _ hk]
    · simp [h1]
  · dsimp only
    by_cases hq : q = q'
    · subst hq
      have e : ∀ i j k, ((if j = q then eA q p i else 0) * if j = q then eB q r k else 0) *
          (B' r' k * A' p' i) = if j = q then A' p' i * eA q p i * (B' r' k * eB q r k) else 0 := by
        intro i j k
        split_ifs <;> ring
      simp only [e, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, ← Finset.sum_mul_sum, heA, heB, mmT, true_and]
      by_cases h1 : p' = p <;> by_cases h2 : r' = r <;> simp [h1, h2, eq_comm (a := r)]
    · rw [show mmT F (Fin I) κ (Fin K) (p, q) (q', r) (r', p') = 0 by simp [mmT, hq]]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : j = q
      · subst h1
        simp [hq]
      · simp [h1]

end ThinMatMul
