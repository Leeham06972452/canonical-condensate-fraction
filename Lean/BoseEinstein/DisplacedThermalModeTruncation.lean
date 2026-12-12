import BoseEinstein.DisplacedThermalTrialWeyl
import BoseEinstein.CuttingMarginals
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Finite-mode approximation of the Weyl-displaced massive Gibbs state

Set the discarded excited coordinates to the vacuum. The retained
oscillators have the exact finite geometric marginal, and the normal
state changes in trace norm by at most twice the discarded occupation
probability.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology InnerProductSpace BigOperators
open private mixedLocalExpectation_summable norm_tsum_le_of_norm_le
  from BoseEinstein.LocalStateCompactness
open private massiveIdealModeGap_pos massiveIdealModeWeight_lt_one
  from BoseEinstein.IdealAnnulusPartition
open private massiveIdealReference_nonzero from BoseEinstein.DisplacedThermalTrialSpectrum

noncomputable section

/-- Keep the constant oscillator and discard the excited occupations
outside a finite set of Fourier modes. -/
def truncateDisplacedOccupation (A : Finset Mode) (x : ℕ × ExcitedOccupation) :
    ℕ × ExcitedOccupation := by
  classical
  exact (x.1, x.2.filter (fun k ↦ k.val ∈ A))

@[simp] theorem truncateDisplacedOccupation_fst (A : Finset Mode) (x : ℕ × ExcitedOccupation) :
    (truncateDisplacedOccupation A x).1 = x.1 := rfl

theorem truncateDisplacedOccupation_excited (A : Finset Mode) (x : ℕ × ExcitedOccupation)
    (k : {k : Mode // k ≠ 0}) :
    (truncateDisplacedOccupation A x).2 k = if k.val ∈ A then x.2 k else 0 := by
  classical
  simp [truncateDisplacedOccupation, Finsupp.filter_apply]

@[simp] theorem truncateDisplacedOccupation_idempotent (A : Finset Mode) (x : ℕ × ExcitedOccupation) :
    truncateDisplacedOccupation A (truncateDisplacedOccupation A x) = truncateDisplacedOccupation A x := by
  apply Prod.ext
  · simp only [truncateDisplacedOccupation_fst]
  · ext k
    simp only [truncateDisplacedOccupation_excited]
    split_ifs <;> rfl

theorem eventually_truncateDisplacedOccupation_eq (x : ℕ × ExcitedOccupation) :
    ∀ᶠ A : Finset Mode in atTop, truncateDisplacedOccupation A x = x := by
  classical
  filter_upwards [eventually_ge_atTop (x.2.support.image Subtype.val)] with A hA
  apply Prod.ext
  · exact truncateDisplacedOccupation_fst A x
  · ext k
    rw [truncateDisplacedOccupation_excited]
    by_cases hk : x.2 k = 0
    · simp [hk]
    · exact ite_eq_left (hA (Finset.mem_image.mpr ⟨k, Finsupp.mem_support_iff.mpr hk, rfl⟩))

/-- The probability of occupying an excited mode outside the finite cut. -/
def displacedThermalDiscardedMass (L : SideLength) (β m : ℝ) (A : Finset Mode) : ℝ :=
  ∑' x, if truncateDisplacedOccupation A x = x then 0 else displacedThermalWeight L β m x

theorem displacedThermalDiscardedMass_nonneg (L : SideLength) (β m : ℝ) (A : Finset Mode) :
    0 ≤ displacedThermalDiscardedMass L β m A := by
  unfold displacedThermalDiscardedMass
  exact tsum_nonneg (fun x ↦ by split_ifs <;> first | exact le_rfl | exact (displacedThermalWeight_pos _ _ _ _).le)

theorem tendsto_displacedThermalDiscardedMass (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    Tendsto (displacedThermalDiscardedMass L β m) atTop (𝓝 0) := by
  let p := displacedThermalWeight L β m
  let g (A : Finset Mode) (x : ℕ × ExcitedOccupation) :=
    if truncateDisplacedOccupation A x = x then (0 : ℝ) else p x
  have ht (x : ℕ × ExcitedOccupation) : Tendsto (fun A ↦ g A x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_truncateDisplacedOccupation_eq x] with A hA
    exact (ite_eq_left hA).symm
  have hb (A : Finset Mode) (x : ℕ × ExcitedOccupation) : ‖g A x‖ ≤ p x := by
    unfold g
    split_ifs
    · simpa only [norm_zero] using (displacedThermalWeight_pos L β m x).le
    · rw [Real.norm_of_nonneg (displacedThermalWeight_pos L β m x).le]
  have h := tendsto_tsum_of_dominated_convergence
    (displacedThermalWeight_hasSum L hβ hm).summable ht (Eventually.of_forall hb)
  rw [tsum_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun A ↦ tsum_congr fun x ↦ by
    unfold g
    split_ifs <;> rfl

/-- The spectrum of the mode-truncated ideal reference in the same
Weyl-displaced eigenbasis as the full state. -/
def displacedThermalTruncatedWeight (L : SideLength) (β m : ℝ) (A : Finset Mode) :
    ℕ × ExcitedOccupation → ℝ :=
  discreteMarginal (truncateDisplacedOccupation A) (displacedThermalWeight L β m)

theorem displacedThermalTruncatedWeight_hasSum (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (A : Finset Mode) :
    HasSum (displacedThermalTruncatedWeight L β m A) 1 :=
  discreteMarginal_hasSum _ (displacedThermalWeight_hasSum L hβ hm)

/-- Mode occupations, in the coordinates before Weyl displacement. -/
def displacedThermalOccupationCounts (x : ℕ × ExcitedOccupation) : Mode → ℕ :=
  (grandOccupationZeroModeEquiv.symm x).2.modeCounts

@[simp] theorem displacedThermalOccupationCounts_zero (x : ℕ × ExcitedOccupation) :
    displacedThermalOccupationCounts x 0 = x.1 := by
  simp [displacedThermalOccupationCounts, Occupation.modeCounts]

@[simp] theorem displacedThermalOccupationCounts_excited (x : ℕ × ExcitedOccupation)
    (k : {k : Mode // k ≠ 0}) :
    displacedThermalOccupationCounts x k.val = x.2 k := by
  simp [displacedThermalOccupationCounts, Occupation.modeCounts]

theorem displacedThermalOccupationCounts_injective : Function.Injective displacedThermalOccupationCounts := by
  intro x y h
  apply Prod.ext
  · simpa only [displacedThermalOccupationCounts_zero] using congrFun h 0
  · ext k
    simpa only [displacedThermalOccupationCounts_excited] using congrFun h k.val

private theorem truncatedThermalOccupationCounts_apply (A : Finset Mode) (hA : (0 : Mode) ∈ A)
    (x : ℕ × ExcitedOccupation) (k : Mode) :
    displacedThermalOccupationCounts (truncateDisplacedOccupation A x) k =
      if k ∈ A then displacedThermalOccupationCounts x k else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [hA]
  · let k' : {k : Mode // k ≠ 0} := ⟨k, hk⟩
    change displacedThermalOccupationCounts (truncateDisplacedOccupation A x) k'.val =
      if k'.val ∈ A then displacedThermalOccupationCounts x k'.val else 0
    rw [displacedThermalOccupationCounts_excited, truncateDisplacedOccupation_excited,
      displacedThermalOccupationCounts_excited]

private theorem massiveIdealReference_ae_displacedThermalOccupationCounts (L : SideLength)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    ∀ᵐ q ∂massiveIdealReference L hβ.le hm.le, q ∈ range displacedThermalOccupationCounts := by
  filter_upwards [massiveIdealReference_ae_finite_mode_support L hβ hm] with q hq
  let a := Finsupp.ofSupportFinite q hq
  let x : Σ n : ℕ, Occupation n := ⟨a.sum (fun _ j ↦ j), ⟨a, rfl⟩⟩
  refine ⟨grandOccupationZeroModeEquiv x, ?_⟩
  unfold displacedThermalOccupationCounts
  rw [Equiv.symm_apply_apply]
  exact Finsupp.ofSupportFinite_coe (f := q)

private theorem massiveIdealReference_measure_eq_tsum_displaced (L : SideLength)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (S : Set (Mode → ℕ)) :
    (massiveIdealReference L hβ.le hm.le).real S =
      ∑' x : {x : ℕ × ExcitedOccupation // displacedThermalOccupationCounts x ∈ S},
        displacedThermalWeight L β m x.val := by
  classical
  let ν := massiveIdealReference L hβ.le hm.le
  let I := {x : ℕ × ExcitedOccupation // displacedThermalOccupationCounts x ∈ S}
  let F (x : I) := displacedThermalOccupationCounts x.val
  have hF : Function.Injective F := displacedThermalOccupationCounts_injective.comp Subtype.val_injective
  have hFull : range F =ᵐ[ν] S := by
    filter_upwards [massiveIdealReference_ae_displacedThermalOccupationCounts L hβ hm] with q hq
    apply propext
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro h
      obtain ⟨i, rfl⟩ := hq
      exact ⟨⟨i, h⟩, rfl⟩
  have hSet : (⋃ x : I, {F x}) = range F := by
    ext q
    simp only [mem_iUnion, mem_singleton_iff, mem_range]
    exact exists_congr (fun _ ↦ eq_comm)
  have hμ : ν S = ∑' x : I, ν {F x} := by
    rw [← measure_iUnion (fun _ _ h ↦ Set.disjoint_singleton.2 (fun he ↦ h (hF he)))
      (fun _ ↦ measurableSet_singleton _), hSet, measure_congr hFull]
  change (ν S).toReal = _
  rw [hμ, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top ν _)]
  exact tsum_congr (fun i ↦ (displacedThermalWeight_eq_measured L hβ hm i.val).symm)

set_option maxHeartbeats 1050000 in
/-- The truncated spectral weights are exactly the finite product of
geometric Gibbs probabilities on the retained frequencies. -/
theorem displacedThermalTruncatedWeight_eq_product (L : SideLength)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (A : Finset Mode) (hA : (0 : Mode) ∈ A)
    (x : ℕ × ExcitedOccupation) :
    displacedThermalTruncatedWeight L β m A x =
      if truncateDisplacedOccupation A x = x then ∏ k : A,
        (1 - massiveIdealModeWeight L β m k.val) *
          massiveIdealModeWeight L β m k.val ^ displacedThermalOccupationCounts x k.val else 0 := by
  classical
  by_cases hx : truncateDisplacedOccupation A x = x
  · rw [ite_eq_left hx]
    let ν := massiveIdealReference L hβ.le hm.le
    let q := massiveIdealModeWeight L β m
    let R : (Mode → ℕ) → (A → ℕ) := A.restrict
    let S := R ⁻¹' {R (displacedThermalOccupationCounts x)}
    have hR : Measurable R := Measurable.of_eval fun k ↦ measurable_pi_apply k.val
    have hEq (y : ℕ × ExcitedOccupation) :
        truncateDisplacedOccupation A y = x ↔ displacedThermalOccupationCounts y ∈ S := by
      change truncateDisplacedOccupation A y = x ↔ R (displacedThermalOccupationCounts y) =
        R (displacedThermalOccupationCounts x)
      constructor
      · intro h
        funext k
        change displacedThermalOccupationCounts y k.val = displacedThermalOccupationCounts x k.val
        rw [← h, truncatedThermalOccupationCounts_apply A hA, ite_eq_left k.property]
      · intro h
        apply displacedThermalOccupationCounts_injective
        funext k
        rw [truncatedThermalOccupationCounts_apply A hA]
        by_cases hk : k ∈ A
        · rw [ite_eq_left hk]
          exact congrFun h ⟨k, hk⟩
        · rw [ite_eq_right hk, ← hx, truncatedThermalOccupationCounts_apply A hA, ite_eq_right hk]
    let E : {y // truncateDisplacedOccupation A y = x} ≃
        {y // displacedThermalOccupationCounts y ∈ S} :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun y ↦ hEq y)
    unfold displacedThermalTruncatedWeight discreteMarginal
    have hTrunc : (∑' i : {y // truncateDisplacedOccupation A y = x},
        displacedThermalWeight L β m i.val) =
        ∑' i : {y // displacedThermalOccupationCounts y ∈ S}, displacedThermalWeight L β m i.val :=
      E.tsum_eq (fun i ↦ displacedThermalWeight L β m i.val)
    rw [hTrunc, ← massiveIdealReference_measure_eq_tsum_displaced L hβ hm S]
    let p (k : Mode) := idealGeometricSuccess (idealModeGap L β m k)
      (idealModeGap_nonneg L hβ.le hm.le k)
    have hMap : ν.map R = Measure.pi (fun k : A ↦ geometricMeasure (p k.val)) :=
      Measure.infinitePi_map_restrict (fun k : Mode ↦ geometricMeasure (p k))
    change (ν S).toReal = _
    rw [← Measure.map_apply hR (measurableSet_singleton (R (displacedThermalOccupationCounts x))),
      hMap, Measure.pi_singleton]
    have hEntry (k : A) : geometricMeasure (p k.val) {R (displacedThermalOccupationCounts x) k} =
        ENNReal.ofReal (q k.val ^ displacedThermalOccupationCounts x k.val * (1 - q k.val)) := by
      rw [geometricMeasure_singleton (idealGeometricSuccess_ne_zero
        (massiveIdealModeGap_pos L hβ hm k.val))]
      simp only [idealGeometricSuccess, sub_sub_cancel]
      rfl
    simp_rw [hEntry]
    rw [ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro k _
    have hq₀ : 0 ≤ q k.val := Real.exp_nonneg _
    have hq₁ : 0 ≤ 1 - q k.val := sub_nonneg.2 (massiveIdealModeWeight_lt_one L hβ hm k.val).le
    rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hq₀ _) hq₁)]
    exact mul_comm _ _
  · rw [ite_eq_right hx]
    unfold displacedThermalTruncatedWeight discreteMarginal
    have : IsEmpty {y : ℕ × ExcitedOccupation // truncateDisplacedOccupation A y = x} := by
      refine ⟨fun y ↦ hx ?_⟩
      rw [← y.property, truncateDisplacedOccupation_idempotent]
    exact tsum_empty

set_option maxHeartbeats 950000 in
/-- The discarded probability is at most the sum of the Boltzmann
fugacities of discarded modes. -/
theorem displacedThermalDiscardedMass_le_weight_tail (L : SideLength)
    {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (A : Finset Mode) (hA : (0 : Mode) ∈ A) :
    displacedThermalDiscardedMass L β m A ≤
      ∑' k : {k : Mode // k ∉ A}, massiveIdealModeWeight L β m k.val := by
  classical
  let ν := massiveIdealReference L hβ.le hm.le
  let q := massiveIdealModeWeight L β m
  let S := ⋃ k : {k : Mode // k ∉ A}, {y : Mode → ℕ | y k.val ≠ 0}
  have hBad (x : ℕ × ExcitedOccupation) :
      displacedThermalOccupationCounts x ∈ S ↔ truncateDisplacedOccupation A x ≠ x := by
    simp only [S, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨k, hne⟩ h
      apply hne
      rw [← h, truncatedThermalOccupationCounts_apply A hA, ite_eq_right k.property]
    · intro h
      by_contra! hn
      apply h
      apply displacedThermalOccupationCounts_injective
      funext k
      rw [truncatedThermalOccupationCounts_apply A hA]
      by_cases hk : k ∈ A
      · rw [ite_eq_left hk]
      · rw [ite_eq_right hk]
        exact (hn ⟨k, hk⟩).symm
  have hMass : ν.real S = displacedThermalDiscardedMass L β m A := by
    unfold displacedThermalDiscardedMass
    rw [massiveIdealReference_measure_eq_tsum_displaced L hβ hm S]
    let T : Set (ℕ × ExcitedOccupation) := {x | displacedThermalOccupationCounts x ∈ S}
    refine (tsum_subtype T (displacedThermalWeight L β m)).trans (tsum_congr (fun x ↦ ?_))
    by_cases hx : truncateDisplacedOccupation A x = x
    · have hn : x ∉ T := fun h ↦ (hBad x).mp h hx
      exact (indicator_of_notMem hn _).trans (ite_eq_left hx).symm
    · have hMem : x ∈ T := (hBad x).mpr hx
      exact (indicator_of_mem hMem _).trans (ite_eq_right hx).symm
  rw [← hMass]
  have hB : ν S ≤ ∑' k : {k : Mode // k ∉ A}, ENNReal.ofReal (q k.val) := by
    unfold S
    refine (measure_iUnion_le _).trans_eq (tsum_congr fun k ↦ ?_)
    exact massiveIdealReference_nonzero L hβ hm k.val
  have hS : Summable (fun k : {k : Mode // k ∉ A} ↦ q k.val) :=
    (summable_massiveIdealModeWeight L hβ m).subtype _
  have hq₀ (k : {k : Mode // k ∉ A}) : 0 ≤ q k.val := Real.exp_nonneg _
  rw [← ENNReal.ofReal_tsum_of_nonneg hq₀ hS] at hB
  exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hq₀) hB

/-- Normal-state expectation of the full displaced Gibbs density. -/
def weylDisplacedThermalExpectation (L : SideLength) (β m D : ℝ) :
    LocalExpectation (OccupationAmplitudes (ℕ × ExcitedOccupation)) :=
  mixedLocalExpectation (displacedThermalWeight L β m)
    (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D)))

/-- Normal-state expectation after vacuum replacement in the discarded modes. -/
def weylDisplacedThermalTruncatedExpectation (L : SideLength) (β m D : ℝ) (A : Finset Mode) :
    LocalExpectation (OccupationAmplitudes (ℕ × ExcitedOccupation)) :=
  mixedLocalExpectation (displacedThermalWeight L β m)
    (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D)) ∘ truncateDisplacedOccupation A)

theorem weylDisplacedThermalExpectation_apply_eq_trace
    (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (D : ℝ)
    (M : OccupationAmplitudes (ℕ × ExcitedOccupation) →L[ℂ]
      OccupationAmplitudes (ℕ × ExcitedOccupation)) :
    let B := displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))
    weylDisplacedThermalExpectation L β m D M =
      ∑' x, ⟪B x, M (weylDisplacedThermalOperator L hβ hm D (B x))⟫_ℂ := by
  intro B
  let p := displacedThermalWeight L β m
  have h := mixedLocalExpectation_summable p B (fun x ↦ (displacedThermalWeight_pos _ _ _ _).le)
    (displacedThermalWeight_hasSum L hβ hm).summable (fun x ↦ (B.orthonormal.norm_eq_one x).le)
  let E : LocalExpectation (OccupationAmplitudes (ℕ × ExcitedOccupation)) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ _ M
  have hE := (h.hasSum.mapL E).tsum_eq.symm
  change weylDisplacedThermalExpectation L β m D M = _
  unfold weylDisplacedThermalExpectation mixedLocalExpectation
  exact hE.trans (tsum_congr fun x ↦ by
    change (p x : ℂ) * ⟪B x, M (B x)⟫_ℂ = _
    rw [(weylDisplacedThermalOperator_spectrum L hβ hm D).2 x |>.1, map_smul, inner_smul_right])

theorem weylDisplacedThermalTruncatedExpectation_eq_mixed
    (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (D : ℝ) (A : Finset Mode) :
    weylDisplacedThermalTruncatedExpectation L β m D A =
      mixedLocalExpectation (displacedThermalTruncatedWeight L β m A)
        (displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))) := by
  let p := displacedThermalWeight L β m
  let T := truncateDisplacedOccupation A
  let B := displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))
  have hP := (displacedThermalWeight_hasSum L hβ hm).summable
  have h := mixedLocalExpectation_summable p (B ∘ T) (fun x ↦ (displacedThermalWeight_pos _ _ _ _).le)
    hP (fun x ↦ (B.orthonormal.norm_eq_one (T x)).le)
  unfold weylDisplacedThermalTruncatedExpectation mixedLocalExpectation
  refine ((h.hasSum.tsum_fiberwise T).congr_fun (fun x ↦ ?_)).tsum_eq.symm
  have hRow := ((hP.subtype {y | T y = x}).hasSum.mapL Complex.ofRealCLM).smul_const
    (vectorExpectation (B x))
  exact (hRow.congr_fun (fun y ↦ by
    change (p y.val : ℂ) • vectorExpectation (B (T y.val)) =
      (p y.val : ℂ) • vectorExpectation (B x)
    rw [y.property])).tsum_eq.symm

set_option maxHeartbeats 1100000 in
/-- This is a trace-norm bound, expressed as the norm of the difference
of normal expectations on the bounded operators. -/
theorem norm_weylDisplacedThermalTruncatedExpectation_sub_le
    (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (D : ℝ) (A : Finset Mode) :
    ‖weylDisplacedThermalTruncatedExpectation L β m D A - weylDisplacedThermalExpectation L β m D‖ ≤
      2 * displacedThermalDiscardedMass L β m A := by
  let p := displacedThermalWeight L β m
  let B := displacedThermalEigenbasis (oneModeWeyl (constantOrbitalDisplacement L D))
  let g (x : ℕ × ExcitedOccupation) := if truncateDisplacedOccupation A x = x then 0 else p x
  have hp (x) : 0 ≤ p x := (displacedThermalWeight_pos _ _ _ _).le
  have hP := (displacedThermalWeight_hasSum L hβ hm).summable
  have hg : Summable g := hP.of_nonneg_of_le (fun x ↦ by
    unfold g
    split_ifs <;> first | exact le_rfl | exact hp x) (fun x ↦ by
    unfold g
    split_ifs <;> first | exact le_rfl | exact hp x)
  have hB : ∀ x, ‖B x‖ ≤ 1 := fun x ↦ (B.orthonormal.norm_eq_one x).le
  have hNorm (x) : ‖vectorExpectation (B x)‖ ≤ 1 := by
    simpa only [B.orthonormal.norm_eq_one x, one_pow] using norm_vectorExpectation_le (B x)
  unfold weylDisplacedThermalTruncatedExpectation weylDisplacedThermalExpectation mixedLocalExpectation
  rw [← (mixedLocalExpectation_summable p (B ∘ truncateDisplacedOccupation A) hp hP
    (fun x ↦ hB _)).tsum_sub (mixedLocalExpectation_summable p B hp hP hB)]
  change _ ≤ 2 * (∑' x, g x)
  rw [← hg.tsum_mul_left 2]
  apply norm_tsum_le_of_norm_le (hg.mul_left 2)
  intro x
  change ‖(p x : ℂ) • vectorExpectation (B (truncateDisplacedOccupation A x)) -
    (p x : ℂ) • vectorExpectation (B x)‖ ≤ 2 * g x
  by_cases hx : truncateDisplacedOccupation A x = x
  · simp [hx, g]
  · change ‖(p x : ℂ) • vectorExpectation (B (truncateDisplacedOccupation A x)) -
      (p x : ℂ) • vectorExpectation (B x)‖ ≤ 2 * (if truncateDisplacedOccupation A x = x then 0 else p x)
    rw [ite_eq_right hx]
    let a := vectorExpectation (B (truncateDisplacedOccupation A x))
    let b := vectorExpectation (B x)
    change ‖(p x : ℂ) • a - (p x : ℂ) • b‖ ≤ _
    rw [show (p x : ℂ) • a - (p x : ℂ) • b = (p x : ℂ) • (a - b) from
      (smul_sub (p x : ℂ) a b).symm]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hp x), mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by linarith only [hNorm (truncateDisplacedOccupation A x), hNorm x])) (hp x)

theorem tendsto_weylDisplacedThermalTruncatedExpectation
    (L : SideLength) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (D : ℝ) :
    Tendsto (weylDisplacedThermalTruncatedExpectation L β m D) atTop
      (𝓝 (weylDisplacedThermalExpectation L β m D)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq_norm]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun A ↦ norm_weylDisplacedThermalTruncatedExpectation_sub_le L hβ hm D A)
    (by simpa only [mul_zero] using (tendsto_displacedThermalDiscardedMass L hβ hm).const_mul 2)

end
end BoseEinstein
