import BoseEinstein.MarkedSegmentCounting
import BoseEinstein.AnnulusChernoff
import BoseEinstein.DeletionTransportSeparatedGibbs

/-! Independent marking tests on disjoint enlarged cycle blocks. -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

private theorem measurePreserving_markBlockRestriction (α : Set.Icc (0 : ℝ) 1)
    (block : J → Finset ι) (hdis : Pairwise (fun j k ↦ Disjoint (block j) (block k))) :
    MeasurePreserving (fun (m : ι → Bool) (j : J) (x : block j) ↦ m x)
      (markLaw α) (Measure.pi (fun j ↦ markLaw (ι := block j) α)) := by
  classical
  let μ := bernoulliMeasure true false α
  let U := Finset.univ.biUnion block
  let f : (Σ j, ↥(block j)) → U := fun a ↦
    ⟨a.2, Finset.mem_biUnion.mpr ⟨a.1, Finset.mem_univ _, a.2.property⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨j, x⟩ ⟨k, y⟩ h
      have hxy : x.val = y.val := congrArg Subtype.val h
      have hjk : j = k := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdis hne) x.property (hxy ▸ y.property)
      subst k
      have h' : x = y := Subtype.ext hxy
      subst y
      rfl
    · intro x
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp x.property
      exact ⟨⟨j, ⟨x, hj⟩⟩, Subtype.ext rfl⟩
  let e := Equiv.ofBijective f hf
  let curry := MeasurableEquiv.piCurry (fun j (_ : block j) ↦ Bool)
  have hCurry : MeasurePreserving curry (Measure.pi (fun _ : Σ j, ↥(block j) ↦ μ))
      (Measure.pi (fun j ↦ Measure.pi (fun _ : block j ↦ μ))) :=
    (MeasurePreserving.symm curry.symm (measurePreserving_deletionBlockFlatten
      (fun _ : Σ j, ↥(block j) ↦ μ)))
  let hSplit := measurePreserving_piEquivPiSubtypeProd (α := fun _ : ι ↦ Bool)
    (fun _ ↦ μ) (fun x ↦ x ∈ U)
  have hRestrict : MeasurePreserving (fun (m : ι → Bool) (x : U) ↦ m x)
      (markLaw α) (Measure.pi (fun _ : U ↦ μ)) := by
    convert measurePreserving_fst.comp hSplit using 1 <;> try rfl
    congr 1
    exact Subsingleton.elim _ _
  have hComp := hCurry.comp ((measurePreserving_piCongrLeft (fun _ : Σ j, ↥(block j) ↦ μ)
    e.symm).comp hRestrict)
  convert hComp using 1 <;> try rfl
  funext m j x
  simp only [Function.comp_apply, curry, MeasurableEquiv.coe_piCurry, Sigma.curry,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm]
  rfl

private theorem iIndepFun_markBlockTest (α : Set.Icc (0 : ℝ) 1)
    (block : J → Finset ι) (hdis : Pairwise (fun j k ↦ Disjoint (block j) (block k)))
    (X : (j : J) → (block j → Bool) → ℝ) :
    iIndepFun (fun j (m : ι → Bool) ↦ X j (fun x ↦ m x)) (markLaw α) := by
  classical
  let η := markLaw (ι := ι) α
  let ν := Measure.pi (fun j ↦ markLaw (ι := block j) α)
  let ρ (m : ι → Bool) (j : J) (x : block j) := m x
  let _ : IsProbabilityMeasure η := by unfold η markLaw; infer_instance
  let _ (j : J) : IsProbabilityMeasure (markLaw (ι := block j) α) := by
    unfold markLaw
    infer_instance
  have hρ : MeasurePreserving ρ η ν := measurePreserving_markBlockRestriction α block hdis
  let Y (j : J) (m : (j : J) → block j → Bool) := X j (m j)
  have hY (j : J) : Measurable (Y j) :=
    (measurable_of_countable (X j)).comp (measurable_pi_apply j)
  have hInd : iIndepFun Y ν := iIndepFun_pi (fun j ↦ (measurable_of_countable (X j)).aemeasurable)
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ ((hY j).comp hρ.measurable).aemeasurable)).mpr ?_
  change η.map ((fun m j ↦ Y j m) ∘ ρ) = Measure.pi (fun j ↦ η.map (Y j ∘ ρ))
  rw [← Measure.map_map (Measurable.of_eval hY) hρ.measurable, hρ.map_eq,
    hInd.map_fun_eq_pi_map (fun j ↦ (hY j).aemeasurable)]
  congr 1
  funext j
  rw [← Measure.map_map (hY j) hρ.measurable, hρ.map_eq]

/-- A successful block has one indicated mark and no other mark in the block. -/
def blockMarkSuccess (block indicated : Finset ι) : Set (ι → Bool) :=
  {m | ∃ x ∈ indicated, m x = true ∧ ∀ y ∈ block.erase x, m y = false}

/-- Real probability of a sole indicated mark. -/
theorem markLaw_real_blockMarkSuccess (α : Set.Icc (0 : ℝ) 1)
    {block indicated : Finset ι} (hsub : indicated ⊆ block) :
    (markLaw α).real (blockMarkSuccess block indicated) =
      (indicated.card : ℝ) * ((α : ℝ) * (1 - (α : ℝ)) ^ (block.card - 1)) := by
  unfold blockMarkSuccess Measure.real
  rw [markLaw_one_indicated_mark α hsub, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_natCast]
  simp

omit [Fintype ι] in
private theorem blockMarkSum_le_eligible (σ : Equiv.Perm ι) (periods : ℕ)
    (candidates : Finset ι) (block indicated : J → Finset ι)
    (hsub : ∀ j, indicated j ⊆ block j) (hcan : ∀ j, indicated j ⊆ candidates)
    (hdis : Pairwise (fun j k ↦ Disjoint (block j) (block k)))
    (hwindow : ∀ j x, x ∈ indicated j → ∀ k : ℕ, 0 < k → k ≤ periods →
      (σ ^ k) x ∈ (block j).erase x ∧ (σ⁻¹ ^ k) x ∈ (block j).erase x)
    (m : ι → Bool) :
    (∑ j, (blockMarkSuccess (block j) (indicated j)).indicator (fun _ ↦ (1 : ℝ)) m) ≤
      ((eligibleCenters σ periods candidates m).card : ℝ) := by
  classical
  let S := Finset.univ.filter (fun j ↦ m ∈ blockMarkSuccess (block j) (indicated j))
  have hsum : (∑ j, (blockMarkSuccess (block j) (indicated j)).indicator (fun _ ↦ (1 : ℝ)) m) =
      (S.card : ℝ) := by
    simp [S, Set.indicator]
  rw [hsum]
  have hchoose (j : S) : ∃ x ∈ indicated j.val, m x = true ∧ ∀ y ∈ (block j.val).erase x, m y = false :=
    (Finset.mem_filter.mp j.property).2
  choose x hx htest using hchoose
  have hxin (j : S) : x j ∈ eligibleCenters σ periods candidates m :=
    mem_eligibleCenters.mpr ⟨hcan _ (hx j), eligible_of_single_mark (htest j).1 (htest j).2
      (hwindow _ _ (hx j))⟩
  have hinj : Function.Injective (fun j : S ↦ (⟨x j, hxin j⟩ : eligibleCenters σ periods candidates m)) := by
    intro j k h
    apply Subtype.ext
    by_contra hne
    have hxy : x j = x k := congrArg Subtype.val h
    exact Finset.disjoint_left.mp (hdis hne) (hsub _ (hx j)) (hxy ▸ hsub _ (hx k))
  exact_mod_cast (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj :
    S.card ≤ (eligibleCenters σ periods candidates m).card)

/-- The physical candidate count has an exponential lower tail whenever
disjoint enlarged cycle blocks cover enough indicated vertices. -/
theorem markLaw_real_eligibleCenters_le_of_blocks (α : Set.Icc (0 : ℝ) 1)
    (σ : Equiv.Perm ι) (periods : ℕ) (candidates : Finset ι) (block indicated : J → Finset ι)
    (hsub : ∀ j, indicated j ⊆ block j) (hcan : ∀ j, indicated j ⊆ candidates)
    (hdis : Pairwise (fun j k ↦ Disjoint (block j) (block k)))
    (hwindow : ∀ j x, x ∈ indicated j → ∀ k : ℕ, 0 < k → k ≤ periods →
      (σ ^ k) x ∈ (block j).erase x ∧ (σ⁻¹ ^ k) x ∈ (block j).erase x)
    {m₀ u : ℝ}
    (hmean : m₀ ≤ ∑ j, (indicated j).card * ((α : ℝ) * (1 - (α : ℝ)) ^ ((block j).card - 1)))
    (hu : u ≤ m₀ / 2) :
    (markLaw α).real {m | ((eligibleCenters σ periods candidates m).card : ℝ) ≤ u} ≤
      Real.exp (-m₀ / 8) := by
  classical
  let η := markLaw (ι := ι) α
  let _ : IsProbabilityMeasure η := by unfold η markLaw; infer_instance
  let X (j : J) := (blockMarkSuccess (block j) (indicated j)).indicator (fun _ ↦ (1 : ℝ))
  have hInd : iIndepFun X η := by
    let Y (j : J) (u : block j → Bool) : ℝ := if
      ∃ x : block j, x.val ∈ indicated j ∧ u x = true ∧ ∀ y : block j, y.val ≠ x.val → u y = false
      then 1 else 0
    have hXY (j : J) (m : ι → Bool) : X j m = Y j (fun x ↦ m x) := by
      have hEvent : m ∈ blockMarkSuccess (block j) (indicated j) ↔
          ∃ x : block j, x.val ∈ indicated j ∧ m x = true ∧ ∀ y : block j, y.val ≠ x.val → m y = false := by
        constructor
        · rintro ⟨x, hx, hm, hfalse⟩
          exact ⟨⟨x, hsub j hx⟩, hx, hm, fun y hy ↦ hfalse y (Finset.mem_erase.mpr ⟨hy, y.property⟩)⟩
        · rintro ⟨x, hx, hm, hfalse⟩
          exact ⟨x, hx, hm, fun y hy ↦ hfalse ⟨y, (Finset.mem_erase.mp hy).2⟩ (Finset.mem_erase.mp hy).1⟩
      change (if m ∈ blockMarkSuccess (block j) (indicated j) then (1 : ℝ) else 0) = _
      rw [hEvent]
      dsimp only [Y]
      split_ifs <;> rfl
    simp_rw [show X = _ from funext (fun j ↦ funext (hXY j))]
    exact iIndepFun_markBlockTest α block hdis Y
  have hInt (j : J) : Integrable (X j) η :=
    (integrable_const (1 : ℝ)).indicator (Set.toFinite _).measurableSet
  have hSq (j : J) (m : ι → Bool) : X j m ^ 2 = X j m := by
    by_cases hm : m ∈ blockMarkSuccess (block j) (indicated j) <;> simp [X, hm]
  let M := ∑ j, ∫ m, X j m ∂η
  have hM : m₀ ≤ M := by
    refine hmean.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    dsimp only [X]
    rw [integral_indicator (Set.toFinite _).measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    exact (markLaw_real_blockMarkSuccess α (hsub j)).symm
  have hTail := independent_lower_tail_of_secondMoments η Finset.univ X hInd hInt
    (fun j ↦ by simpa only [hSq] using hInt j)
    (fun j ↦ Filter.Eventually.of_forall (Set.indicator_nonneg (fun _ _ ↦ zero_le_one)))
    (t := 1 / 2) (by norm_num) (M / 2)
  have hIncl : {m | ((eligibleCenters σ periods candidates m).card : ℝ) ≤ u} ⊆
      {m | (∑ j, X j m) ≤ M - M / 2} := fun m hm ↦
    (blockMarkSum_le_eligible σ periods candidates block indicated hsub hcan hdis hwindow m).trans
      (hm.trans (by linarith))
  calc
    _ ≤ η.real {m | (∑ j, X j m) ≤ M - M / 2} := measureReal_mono hIncl
    _ ≤ _ := hTail.trans (Real.exp_le_exp.mpr (by simp_rw [hSq]; change -(1 / 2) * (M / 2) + _ * M ≤ _; linarith))

end
end BoseEinstein.MarkedSegment
