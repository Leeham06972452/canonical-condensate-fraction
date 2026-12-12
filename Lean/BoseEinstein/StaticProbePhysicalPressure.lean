import BoseEinstein.StaticProbePerturbationSlope
import BoseEinstein.ColdCutProbeTiltState
import BoseEinstein.CanonicalColdEligibleSupply

/-! A pressure-to-shortage reduction for the physical cold cutoff state. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology InnerProductSpace

noncomputable section

private theorem staticFieldHalfOccupation_mul (b : Box) (w : Torus b.side → ℝ) (s : ℝ)
    (ω : ConfigurationPath b.particles b.side) :
    staticFieldHalfOccupation b (fun x ↦ s * w x) ω = s * staticFieldHalfOccupation b w ω := by
  unfold staticFieldHalfOccupation
  simp_rw [← Finset.mul_sum, integral_const_mul]

/-- Placing the field's strength inside its spatial potential agrees with the
signed coupling used in the path pressure. -/
theorem canonicalStaticFieldPressure_repulsive_mul (b : Box) (v : Interaction) (T : Temperature)
    (w : Torus b.side → ℝ) (s : ℝ) :
    canonicalStaticFieldPressure b v T (fun x ↦ s * w x) (-1) =
      canonicalStaticFieldPressure b v T w (-s) := by
  unfold canonicalStaticFieldPressure staticFieldPartitionRatio
  congr 1
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall (fun p ↦ ?_)
  simp only [canonicalStaticFieldOccupation]
  congr 1
  rw [staticFieldHalfOccupation_mul, staticFieldHalfOccupation_mul]
  ring

/-- The weighted endpoint heat trace gives the exact tilted free-energy
difference in the physical canonical ensemble. -/
theorem canonicalStaticFieldPressure_neg_eq_endpointHeatTrace_freeEnergy
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C) :
    let ht := half_pos (inv_pos.mpr T.property)
    let Z := (∑' n : Occupation b.particles, ENNReal.ofReal
      (‖staticProbePathOperator b v hw hw₀ ht ((occupationBasis b) n).val‖ ^ 2)).toReal
    (-canonicalStaticFieldPressure b v T w (-1)) = -T.val * Real.log Z - canonicalFreeEnergy b v T := by
  intro ht Z
  let Z₀ := interactionPartitionFunction b v T
  let R := staticFieldPartitionRatio (canonicalLoopMeasure b v T)
    (canonicalStaticFieldOccupation b T w) ((-1 : ℝ) / T.val)
  have hR : 0 < R := by
    let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
    exact staticFieldPartitionRatio_pos _ (measurable_canonicalStaticFieldOccupation b T hw)
      (abs_canonicalStaticFieldOccupation_le b T hwC) _
  have hTrace : Z = Z₀ * R := by
    dsimp only [Z]
    rw [tsum_staticProbePathOperator_norm_sq_eq_loopMass b v T hw hw₀,
      canonicalStaticFieldLoopMeasure_univ b v T hw hwC hZ, ENNReal.toReal_ofReal (mul_pos hZ hR).le]
  change -(T.val * Real.log R) = -T.val * Real.log Z - (-T.val * Real.log Z₀)
  rw [hTrace, Real.log_mul hZ.ne' hR.ne']
  ring

/-- The actual repulsive path pressure satisfies the Gibbs variational bound
as soon as its diagonal form is identified at zero. The finite trace bound
uses the physical tilted partition function. -/
theorem canonicalStaticFieldPressure_le_sectorTrial_of_diagonals
    (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {w : Torus b.side → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    (s : SectorSpectralTrial b v) (E : s.Index → ℝ) (e : ℝ)
    (hEnergy : HasSum (fun i ↦ s.weight i * E i) e) :
    let F := fun i ↦ staticProbePathDiagonal b v hw hw₀ (formEmbedding b v (s.state i))
    (∀ i, HasDerivWithinAt (F i) (-E i) (Ici 0) 0) →
    -canonicalStaticFieldPressure b v T w (-1) ≤ e - T.val * s.entropy - canonicalFreeEnergy b v T := by
  intro F hDeriv
  let Z := interactionPartitionFunction b v T
  let R := staticFieldPartitionRatio (canonicalLoopMeasure b v T)
    (canonicalStaticFieldOccupation b T w) ((-1 : ℝ) / T.val)
  have hR : 0 < R := by
    let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
    exact staticFieldPartitionRatio_pos _ (measurable_canonicalStaticFieldOccupation b T hw)
      (abs_canonicalStaticFieldOccupation_le b T hwC) _
  have hMass : (canonicalStaticFieldLoopMeasure b v T w (-1) univ).toReal = Z * R := by
    rw [canonicalStaticFieldLoopMeasure_univ b v T hw hwC hZ, ENNReal.toReal_ofReal (mul_pos hZ hR).le]
  have hZero (i : s.Index) : F i 0 = 1 := by
    have h := s.orthonormal_state.norm_eq_one i
    change ‖formEmbedding b v (s.state i)‖ = 1 at h
    simp only [F, staticProbePathDiagonal, lt_irrefl, dite_false, h, one_pow]
  have hTrace (u : Finset s.Index) : (∑ i ∈ u, F i T.val⁻¹) ≤ Z * R := by
    rw [← hMass]
    exact sum_staticProbePathDiagonal_le_loopMass b v T hw hw₀ _ s.orthonormal_state u
  have hDouble (i : s.Index) (t : ℝ) (ht : 0 < t) : F i (t / 2) ^ 2 ≤ F i t :=
    staticProbePathDiagonal_dyadic b v hw hw₀ hwC _ (s.orthonormal_state.norm_eq_one i) ht
  have hUpper := staticProbeFreeEnergy_le_of_semigroupDiagonals T E s.weight F (Z * R)
    s.weight_nonneg s.weight_sum hZero hDouble hDeriv hTrace hEnergy
  rw [Real.log_mul hZ.ne' hR.ne'] at hUpper
  change -T.val * (Real.log Z + Real.log R) ≤ e - T.val * s.entropy at hUpper
  change -(T.val * Real.log R) ≤ e - T.val * s.entropy - (-T.val * Real.log Z)
  linarith only [hUpper]

private theorem coldStaticField_measurable {b : Box} {η : Torus b.side → ℝ}
    (hm : Measurable η) {field : ℝ} : Measurable (fun x ↦ field * η x ^ 2) :=
  (hm.pow_const 2).const_mul field

private theorem coldStaticField_nonneg {b : Box} {η : Torus b.side → ℝ}
    {field : ℝ} (hfield : 0 ≤ field) (x : Torus b.side) : 0 ≤ field * η x ^ 2 :=
  mul_nonneg hfield (sq_nonneg _)

section Cold

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) {η : Torus b.side → ℝ}
  (hm : Measurable η) (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
  (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
  (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K)
  (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
  {field : ℝ} (hfield : 0 ≤ field)

/-- The actual cold cutoff state's energy after adding the probe field. -/
def coldProbeTrialEnergy : (coldCutGibbsTrial b a T hm hη hrange hK₀ hK zero_le_one hZ).Index → ℝ :=
  let s := coldCutGibbsTrial b a T hm hη hrange hK₀ hK zero_le_one hZ
  let S := cutFieldSum b (fun x ↦ η x ^ 2)
  fun i ↦ quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (s.state i).val) +
    field * ∫ X, S X * ‖(formEmbedding b (.hardSphere a) (s.state i)).val X‖ ^ 2

/-- The actual hard-sphere cold cutoff state supplies the required pressure
upper bound from its short-time probe diagonal. -/
theorem canonicalColdCut_laplace_le_of_physicalDiagonals
    {barrier meanBound : ℝ} (hCost : 0 < field + K) (hTemp : T.val * meanBound ≤ barrier / 2) :
    let s := coldCutGibbsTrial b a T hm hη hrange hK₀ hK zero_le_one hZ
    let F := fun i ↦ staticProbePathDiagonal b (.hardSphere a) (coldStaticField_measurable hm (field := field))
      (coldStaticField_nonneg (η := η) hfield) (formEmbedding b (.hardSphere a) (s.state i))
    let E := coldProbeTrialEnergy b a T hm hη hrange hK₀ hK hZ (field := field)
    let μ := canonicalCutLaw b (.hardSphere a) T
    let S := cutFieldSum b (fun x ↦ η x ^ 2)
    (∀ i, HasDerivWithinAt (F i) (-E i) (Ici 0) 0) →
    (∫ X, S X ∂μ) ≤ meanBound →
    barrier ≤ -canonicalStaticFieldPressure b (.hardSphere a) T (fun x ↦ η x ^ 2) (-field) →
    (∫ X, Real.exp (-S X) ∂μ) ≤ Real.exp (-(barrier / (2 * (field + K)))) := by
  intro s F E μ S hDeriv hMean hBarrier
  let M := staticFieldTiltedMean μ S (-1)
  let excess := s.energy - T.val * s.entropy - canonicalFreeEnergy b (.hardSphere a) T
  let w (x : Torus b.side) := field * η x ^ 2
  have hWBound (x : Torus b.side) : |w x| ≤ field := by
    change |field * η x ^ 2| ≤ field
    rw [abs_of_nonneg (coldStaticField_nonneg hfield x)]
    exact mul_le_of_le_one_right hfield (pow_le_one₀ (hrange x).1 (hrange x).2)
  have hOcc := coldCutGibbsTrial_occupation_hasSum b a T hm hη hrange hK₀ hK zero_le_one hZ
  have hEn : HasSum (fun i ↦ s.weight i * E i) (s.energy + field * M) := by
    refine (s.energy_summable.hasSum.add (hOcc.mul_left field)).congr_fun (fun i ↦ ?_)
    change _ = _ + field * (s.weight i * ∫ X, S X * ‖(formEmbedding b (.hardSphere a) (s.state i)).val X‖ ^ 2)
    unfold E coldProbeTrialEnergy
    ring
  have hUpper := canonicalStaticFieldPressure_le_sectorTrial_of_diagonals b (.hardSphere a) T hZ
    (coldStaticField_measurable hm (field := field)) (coldStaticField_nonneg hfield) hWBound
    s E (s.energy + field * M) hEn hDeriv
  rw [canonicalStaticFieldPressure_repulsive_mul] at hUpper
  have hExcess := coldCutGibbsTrial_excessFreeEnergy_le b a T hm hη hrange hK₀ hK zero_le_one hZ
  simp only [one_pow, one_mul] at hExcess
  have hLaplace := canonicalColdCut_laplace_le b (.hardSphere a) T hZ hm hrange
    (excess := excess) hCost hTemp hMean hBarrier (by dsimp only [excess]; linarith only [hUpper]) hExcess
  simpa only [staticFieldPartitionRatio, neg_mul, one_mul] using hLaplace

include hm hη hrange hK₀ hK hZ hfield in
/-- For the physical hard-sphere cutoff, the pressure barrier and thermal
normalization are sufficient for the cold central-cut Laplace estimate. -/
theorem canonicalColdCut_laplace_le_of_pressureBarrier
    {barrier meanBound : ℝ} (hCost : 0 < field + K) (hTemp : T.val * meanBound ≤ barrier / 2) :
    let μ := canonicalCutLaw b (.hardSphere a) T
    let S := cutFieldSum b (fun x ↦ η x ^ 2)
    (∫ X, S X ∂μ) ≤ meanBound →
    barrier ≤ -canonicalStaticFieldPressure b (.hardSphere a) T (fun x ↦ η x ^ 2) (-field) →
    (∫ X, Real.exp (-S X) ∂μ) ≤ Real.exp (-(barrier / (2 * (field + K)))) := by
  intro μ S hMean hBarrier
  refine canonicalColdCut_laplace_le_of_physicalDiagonals b a T hm hη hrange hK₀ hK hZ hfield
    hCost hTemp ?_ hMean hBarrier
  dsimp only
  intro i
  let s := coldCutGibbsTrial b a T hm hη hrange hK₀ hK zero_le_one hZ
  let w (x : Torus b.side) := field * η x ^ 2
  have hp : IsOpenQuotientMap (fun y : Fin 3 → ℝ ↦ fun j ↦ (y j : AddCircle b.side.val)) :=
    IsOpenQuotientMap.piMap (fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk)
  have hCont : Continuous η := hp.continuous_comp_iff.mp hη.continuous
  have hw : Continuous w := (hCont.pow 2).const_mul field
  have hnonneg (x : Torus b.side) : 0 ≤ w x := coldStaticField_nonneg (η := η) hfield x
  have hWBound (x : Torus b.side) : |w x| ≤ field := by
    rw [abs_of_nonneg (hnonneg x)]
    exact mul_le_of_le_one_right hfield (pow_le_one₀ (hrange x).1 (hrange x).2)
  have h := hasDerivWithinAt_staticProbePathDiagonal_hardSphere b a hw hnonneg hWBound (s.state i)
  have hField (X : Configuration b) : cutFieldSum b w X = field * S X := by
    change (∑ i : Fin b.particles, field * η (X i) ^ 2) = field * ∑ i : Fin b.particles, η (X i) ^ 2
    rw [Finset.mul_sum]
  simp_rw [hField, mul_assoc, integral_const_mul] at h
  exact h

end Cold
end
end BoseEinstein
