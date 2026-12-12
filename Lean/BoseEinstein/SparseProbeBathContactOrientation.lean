import BoseEinstein.SparseProbeWarmBathPhaseAlignment

/-! Reversing the proposal path can be transferred to the bath, and the
two-term free bath domination is invariant under this reversal. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private abbrev BathPath (L : SideLength) := ConfigurationPath 1 L

private theorem sparseProbeBinContact_reverse_iff (L : SideLength) (r : ℝ) (p q : BathPath L) :
    (reverseConfigurationPath 1 L p, q) ∈ sparseProbeBinContact L r ↔
      (p, reverseConfigurationPath 1 L q) ∈ sparseProbeBinContact L r := by
  constructor <;> rintro ⟨t, ht⟩
  · exact ⟨reverseTime t, by simpa only [reverseConfigurationPath_apply, reverseTime_reverse] using ht⟩
  · exact ⟨reverseTime t, by simpa only [reverseConfigurationPath_apply, reverseTime_reverse] using ht⟩

/-- The angular alignment reverses one of the two time coordinates.
Moving it from the proposal to the bath keeps the contact integral. -/
theorem sparseProbeBinContactExpectation_reverse_proposal (L : SideLength) (r : ℝ)
    (μ ν : Measure (BathPath L)) [SFinite ν] :
    sparseProbeBinContactExpectation L r (μ.map (reverseConfigurationPath 1 L)) ν =
      sparseProbeBinContactExpectation L r μ (ν.map (reverseConfigurationPath 1 L)) := by
  let R := reverseConfigurationPath 1 L
  let E := sparseProbeBinContact L r
  let f (p : BathPath L × BathPath L) := E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p
  have hR : Measurable R := (reverseConfigurationPath_continuous 1 L).measurable
  have hf : Measurable f := measurable_const.indicator (measurableSet_sparseProbeBinContact L r)
  let F (p : BathPath L) := ∫⁻ q, f (p, q) ∂ν
  have hF : Measurable F := hf.lintegral_prod_right'
  change (∫⁻ p, F p ∂μ.map R) = ∫⁻ p, ∫⁻ q, f (p, q) ∂ν.map R ∂μ
  rw [lintegral_map hF hR]
  apply lintegral_congr
  intro p
  have hG : Measurable (fun q ↦ f (p, q)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_map hG hR]
  apply lintegral_congr
  intro q
  have hEq := sparseProbeBinContact_reverse_iff L r p q
  change E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (R p, q) = E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, R q)
  by_cases h : (R p, q) ∈ E
  · rw [indicator_of_mem h _, indicator_of_mem (hEq.mp h) _]
  · rw [indicator_of_notMem h _, indicator_of_notMem (hEq.not.mp h) _]

/-- Time reversal swaps the two free bath terms. -/
theorem sparseProbeFreeBathLaw_map_reverse (L : SideLength) (s : ℝ) (D : Torus L → ℝ≥0∞)
    (phase : Bool) :
    (sparseProbeFreeBathLaw L s D phase).map (reverseConfigurationPath 1 L) =
      sparseProbeFreeBathLaw L s D (!phase) := by
  let R := reverseConfigurationPath 1 L
  let P (p : Torus L × HalfIncrementPath) := sparseProbeFreeBathPath L p.1 p.2
  have hR : Measurable R := (reverseConfigurationPath_continuous 1 L).measurable
  have hP : Measurable P := measurable_sparseProbeFreeBathPath L
  cases phase
  · simp only [sparseProbeFreeBathLaw, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
    rw [Measure.map_map hR hP]
    rfl
  · simp only [sparseProbeFreeBathLaw, Bool.not_true, ite_true]
    change (((volume.withDensity D).prod (freeHalfIncrementLaw s)).map (R ∘ P)).map R =
      ((volume.withDensity D).prod (freeHalfIncrementLaw s)).map P
    rw [Measure.map_map hR (hR.comp hP)]
    congr 1
    funext p
    exact reverseConfigurationPath_reverse 1 L (P p)

/-- The physically relevant two-term free bath majorant is invariant
under time reversal. -/
theorem sparseProbeFreeBathLaw_sum_map_reverse (L : SideLength) (s : ℝ) (D : Torus L → ℝ≥0∞) :
    (sparseProbeFreeBathLaw L s D false + sparseProbeFreeBathLaw L s D true).map (reverseConfigurationPath 1 L) =
      sparseProbeFreeBathLaw L s D false + sparseProbeFreeBathLaw L s D true := by
  rw [Measure.map_add _ _ (reverseConfigurationPath_continuous 1 L).measurable,
    sparseProbeFreeBathLaw_map_reverse, sparseProbeFreeBathLaw_map_reverse]
  exact add_comm _ _

/-- The same forward/reverse free bath estimate remains valid for the
reversed actual bath marginal. -/
theorem sparseProbeBathDomination_map_reverse (L : SideLength) (s : ℝ) (D : Torus L → ℝ≥0∞)
    (ν : Measure (BathPath L)) (C : ℝ≥0∞)
    (h : ν ≤ C • (sparseProbeFreeBathLaw L s D false + sparseProbeFreeBathLaw L s D true)) :
    ν.map (reverseConfigurationPath 1 L) ≤
      C • (sparseProbeFreeBathLaw L s D false + sparseProbeFreeBathLaw L s D true) := by
  have hR := (reverseConfigurationPath_continuous 1 L).measurable
  exact (Measure.map_mono h hR).trans_eq (by
    rw [Measure.map_smul _ hR.aemeasurable, sparseProbeFreeBathLaw_sum_map_reverse])

end
end BoseEinstein
