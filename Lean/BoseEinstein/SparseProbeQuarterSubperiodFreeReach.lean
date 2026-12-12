import BoseEinstein.SparseProbeQuarterSubperiodPhysicalReach
import BoseEinstein.SparseProbeBalancedRootOffset
import BoseEinstein.SparseProbeBathDensityCap

/-! The Gaussian displacement loss of the two oriented free bath laws. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 1900000 in
/-- Restricting a buffered free bath to a far suffix and a terminal source
keeps one smoothed density at the mark and broadens the other by twice
the duration of the physical suffix. -/
theorem sparseProbeQuarterSubperiod_freeBathFarStep_le (L : SideLength) {t cutoff : ℝ}
    (ht : 0 < t) (hCutoff : 0 ≤ cutoff) {A : Set (Torus L)} (hA : MeasurableSet A)
    {D : Torus L → ℝ≥0∞} (hD : Measurable D) :
    let tail := ENNReal.ofReal ((Real.sqrt 2) ^ 3 * Real.exp (-cutoff ^ 2 / 8))
    (sparseProbeFreeBathLaw L t D false + sparseProbeFreeBathLaw L t D true)
        (sparseProbeQuarterSubperiodFarStep L A (cutoff * Real.sqrt t)) ≤
      tail * (∫⁻ x in A, D x + ∫⁻ y, freeTorusHeatKernel L (2 * t) x y * D y) := by
  intro tail
  let B : Box := ⟨1, L⟩
  let far := sparseProbeQuarterSubperiodFarStep L A (cutoff * Real.sqrt t)
  let E : Set (Torus L × Torus L) := {p | p.2 ∈ A ∧ cutoff * Real.sqrt t < torusDistance L p.2 p.1}
  let C (p : Torus L × Torus L) := E.indicator (fun p ↦ D p.1 + D p.2) p
  let F (p : Torus L × Torus L) := freeTorusHeatKernel L t p.1 p.2 * C p
  have hE : MeasurableSet E := (hA.preimage measurable_snd).inter
    (measurableSet_lt measurable_const ((continuous_torusDistance L).measurable.comp (measurable_snd.prodMk measurable_fst)))
  have hC : Measurable C := ((hD.comp measurable_fst).add (hD.comp measurable_snd)).indicator hE
  have hF : Measurable F := (measurable_freeTorusHeatKernel L t).mul hC
  let proj (p : LabelledEndpoints B) := (p.1 0, p.2 0)
  have hProj : MeasurePreserving proj (EndpointVolume B) ((volume : Measure (Torus L)).prod volume) :=
    (measurePreserving_singletonConfiguration_apply B).prod (measurePreserving_singletonConfiguration_apply B)
  have hFar := measurableSet_sparseProbeQuarterSubperiodFarStep L hA (cutoff * Real.sqrt t)
  have hEq : (sparseProbeFreeBathLaw L t D false + sparseProbeFreeBathLaw L t D true) far =
      ∫⁻ p, F p ∂((volume : Measure (Torus L)).prod volume) := by
    rw [sparseProbeFreeBathLaw_add_eq_withDensity L t hD, withDensity_apply _ hFar, ← lintegral_indicator hFar]
    calc
      _ = ∫⁻ ω, (1 : ℝ≥0∞) * (C ∘ proj) (pathEndpoints B ω) ∂freePathLaw 1 L t := by
        apply lintegral_congr
        intro ω
        change C (proj (pathEndpoints B ω)) = 1 * C (proj (pathEndpoints B ω))
        rw [one_mul]
      _ = ∫⁻ p, bridgeEndpointKernel B t (fun _ ↦ 1) p * (C ∘ proj) p ∂EndpointVolume B :=
        lintegral_freePath_weightedEndpoints B ht measurable_const (hC.comp hProj.measurable)
      _ = ∫⁻ p, F (proj p) ∂EndpointVolume B := by
        apply lintegral_congr
        intro p
        rw [bridgeEndpointKernel_const_one_eq_prod]
        simp only [B, Fin.prod_univ_one, F, proj, Function.comp_apply]
      _ = _ := hProj.lintegral_comp hF
  rw [hEq, lintegral_prod_symm' _ hF]
  let K (x y : Torus L) := freeTorusHeatKernel L (2 * t) x y
  let G (x : Torus L) := D x + ∫⁻ y, K x y * D y
  have hK (x : Torus L) : Measurable (K x) := measurable_freeTorusHeatKernel_right L (2 * t) x
  have hG : Measurable G := hD.add
    (((measurable_freeTorusHeatKernel L (2 * t)).mul (hD.comp measurable_snd)).lintegral_prod_right')
  have hN (x : Torus L) : (∫⁻ y, K x y * (D y + D x)) = G x := by
    simp_rw [mul_add]
    have hFirst : Measurable (fun y ↦ K x y * D y) := (hK x).mul hD
    rw [lintegral_add_left hFirst, lintegral_mul_const _ (hK x)]
    change (∫⁻ y, K x y * D y) + (∫⁻ y, freeTorusHeatKernel L (2 * t) x y) * D x = G x
    rw [
      lintegral_freeTorusHeatKernel_right L (by positivity : 0 < 2 * t) x, one_mul]
    exact add_comm _ _
  rw [← lintegral_const_mul _ hG, ← lintegral_indicator hA]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ A
  · have hMeas : Measurable (fun y ↦ K x y * (D y + D x)) := (hK x).mul (hD.add measurable_const)
    rw [indicator_of_mem hx, ← hN x, ← lintegral_const_mul _ hMeas]
    apply lintegral_mono
    intro y
    by_cases hFar : cutoff * Real.sqrt t < torusDistance L x y
    · have h := freeTorusHeatKernel_anchorTail_le L ht hCutoff x y
      rw [indicator_of_mem (show y ∈ {z | cutoff * Real.sqrt t < torusDistance L x z} from hFar)] at h
      simpa only [F, C, indicator_of_mem (show (y, x) ∈ E from ⟨hx, hFar⟩), freeTorusHeatKernel_symm L t y x,
        K, ← mul_assoc] using mul_le_mul' h (le_rfl (a := D y + D x))
    · simp only [F, C, indicator_of_notMem (show (y, x) ∉ E from fun h ↦ hFar h.2), mul_zero, zero_le]
  · rw [indicator_of_notMem hx]
    have hZero (y : Torus L) : F (y, x) = 0 := by
      simp only [F, C, indicator_of_notMem (show (y, x) ∉ E from fun h ↦ hx h.1), mul_zero]
    simp only [hZero, lintegral_zero, le_rfl]

set_option maxHeartbeats 1700000 in
/-- The physical oriented free bath pays one Gaussian factor and two
times the aggregate translated density cap over a matched source chart. -/
theorem sparseProbeQuarterSubperiod_freeBathFarStep_le_translateCap {I : Type*} [Fintype I]
    (L : SideLength) {t cutoff : ℝ} (ht : 0 < t) (hCutoff : 0 ≤ cutoff) {Q : Set (Torus L)}
    (hQ : MeasurableSet Q) (center : I → Torus L)
    (hDisj : Pairwise fun i j ↦ Disjoint (sparseProbeShiftedCore L Q (center i)) (sparseProbeShiftedCore L Q (center j)))
    {D : Torus L → ℝ≥0∞} (hD : Measurable D) (cap : ℝ≥0∞)
    (hCap : ∀ z, (∑ i, D (z + center i)) ≤ cap) :
    let A := ⋃ i, sparseProbeShiftedCore L Q (center i)
    let tail := ENNReal.ofReal ((Real.sqrt 2) ^ 3 * Real.exp (-cutoff ^ 2 / 8))
    (sparseProbeFreeBathLaw L t D false + sparseProbeFreeBathLaw L t D true)
        (sparseProbeQuarterSubperiodFarStep L A (cutoff * Real.sqrt t)) ≤
      tail * ((2 : ℝ≥0∞) * cap * (volume : Measure (Torus L)) Q) := by
  intro A tail
  have hCore (i : I) : MeasurableSet (sparseProbeShiftedCore L Q (center i)) :=
    measurableSet_sparseProbeShiftedCore L hQ _
  have hA : MeasurableSet A := MeasurableSet.iUnion hCore
  refine (sparseProbeQuarterSubperiod_freeBathFarStep_le L ht hCutoff hA hD).trans (mul_le_mul' le_rfl ?_)
  let G (x : Torus L) := D x + ∫⁻ y, freeTorusHeatKernel L (2 * t) x y * D y
  have hG : Measurable G := hD.add
    (((measurable_freeTorusHeatKernel L (2 * t)).mul (hD.comp measurable_snd)).lintegral_prod_right')
  have hPoint (z : Torus L) : (∑ i, G (z + center i)) ≤ 2 * cap := by
    change (∑ i, (D (z + center i) + (∫⁻ y, freeTorusHeatKernel L (2 * t) (z + center i) y * D y))) ≤ _
    rw [Finset.sum_add_distrib, two_mul cap]
    exact add_le_add (hCap z) (sparseProbe_sum_smoothedDensity_le L (by positivity : 0 < 2 * t) center hD cap
      (Filter.Eventually.of_forall hCap) z)
  change (∫⁻ x in A, G x) ≤ _
  rw [lintegral_iUnion hCore hDisj, tsum_fintype]
  have hShift (i : I) : (∫⁻ x in sparseProbeShiftedCore L Q (center i), G x) = ∫⁻ z in Q, G (z + center i) := by
    rw [← sparseProbe_map_restrict_rootOffset L hQ]
    exact lintegral_map hG (measurable_id.add_const _)
  simp_rw [hShift]
  have hTranslate (i : I) : Measurable (fun z ↦ G (z + center i)) := hG.comp (measurable_id.add_const (center i))
  rw [← lintegral_finsetSum _ (fun i _ ↦ hTranslate i)]
  exact (lintegral_mono hPoint).trans_eq (by simp)

end
end BoseEinstein
