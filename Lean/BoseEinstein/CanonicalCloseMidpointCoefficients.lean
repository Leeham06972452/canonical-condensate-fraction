import BoseEinstein.CanonicalCloseProbeMomentTail
import BoseEinstein.CanonicalSubperiodColdScoreMoments

/-! # Exact free bridge and physical Gibbs expressions for the cut probe -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

/-- A position multiplier at a free bridge's internal cut has exactly
the two adjacent heat factors, pointwise in the prescribed endpoints. -/
theorem bridgeEndpointKernel_cutMultiplier_eq_lintegral (b : Box) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (p : LabelledEndpoints b)
    {f : Configuration b → ℝ≥0∞} (hf : Measurable f) :
    bridgeEndpointKernel b (l + r) (fun ω ↦ f (ω (subperiodCutTime l r hl hr))) p =
      ∫⁻ x, (bridgeEndpointKernel b l (fun _ ↦ 1) (p.1, x) *
        bridgeEndpointKernel b r (fun _ ↦ 1) (x, p.2)) * f x := by
  let g (w : LabelledEndpoints b × ConfigurationPath b.particles b.side) :=
    f (w.2 (subperiodCutTime l r hl hr))
  have hG : Measurable g := hf.comp ((continuous_eval_const _).measurable.comp measurable_snd)
  change bridgeEndpointKernel b (l + r) (fun ω ↦ g (p, ω)) p = _
  rw [bridgeEndpointKernel_eq_mul_pinnedPathWeightMean b (add_pos hl hr) hG p]
  exact freePinnedPathLaw_subperiodMidpoint b hl hr p hf

/-- The one-particle charge for testing occupation at a prescribed point
of a canonical short window. -/
def closeProbeArcScore (L : SideLength) (A : Set (Torus L)) (u : Time) (z : ℝ)
    (ω : ConfigurationPath 1 L) : ℝ :=
  z * A.indicator (fun _ ↦ 1) (ω u 0)

theorem measurable_closeProbeArcScore (L : SideLength) {A : Set (Torus L)} (hA : MeasurableSet A)
    (u : Time) (z : ℝ) : Measurable (closeProbeArcScore L A u z) := by
  have hPos : Measurable (fun ω : ConfigurationPath 1 L ↦ ω u 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp (continuous_eval_const u).measurable
  exact ((measurable_const.indicator hA).comp hPos : Measurable
    (fun ω : ConfigurationPath 1 L ↦ A.indicator (fun _ ↦ (1 : ℝ)) (ω u 0))).const_mul z

/-- The endpoint insertion used for close-pair detection has a pointwise
thin-region heat representation before any canonical averaging. -/
theorem bridgeEndpointKernel_closeProbeArcScore_eq (b : Box) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (p : LabelledEndpoints (b.withParticles 1))
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (z : ℝ) :
    bridgeEndpointKernel (b.withParticles 1) (l + r) (fun ω ↦ ENNReal.ofReal
      (Real.exp (closeProbeArcScore b.side A (subperiodCutTime l r hl hr) z ω) - 1)) p =
      ∫⁻ x : Configuration (b.withParticles 1), (bridgeEndpointKernel (b.withParticles 1) l (fun _ ↦ 1) (p.1, x) *
        bridgeEndpointKernel (b.withParticles 1) r (fun _ ↦ 1) (x, p.2)) *
        A.indicator (fun _ ↦ ENNReal.ofReal (Real.exp z - 1)) (x 0) := by
  let f (x : Configuration (b.withParticles 1)) := A.indicator (fun _ ↦ ENNReal.ofReal (Real.exp z - 1)) (x 0)
  have hf : Measurable f := (measurable_const.indicator hA).comp (measurable_pi_apply (0 : Fin 1))
  have hEq (ω : ConfigurationPath 1 b.side) :
      ENNReal.ofReal (Real.exp (closeProbeArcScore b.side A (subperiodCutTime l r hl hr) z ω) - 1) =
        f (ω (subperiodCutTime l r hl hr)) := by
    by_cases h : ω (subperiodCutTime l r hl hr) 0 ∈ A <;> simp [closeProbeArcScore, f, h]
  simp_rw [hEq]
  exact bridgeEndpointKernel_cutMultiplier_eq_lintegral (b.withParticles 1) hl hr p hf

/-- The actual position probe moment is the positive finite sum of the
short-path arc coefficients. Stationarity permits an interior probe
time so that the free bridge majorant can retain its heat smoothing. -/
theorem lintegral_canonicalCutLaw_closeProbeMoment_eq_arcCoefficients (b : Box)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (α : Icc (0 : ℝ) 1) (t : ℝ) (ht : 0 < t) (hShort : t < T.val⁻¹ / 2) (u : Time)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) {z : ℝ} (hz : 0 ≤ z) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (z * cutProbeCount b A x)) ∂canonicalCutLaw b (.hardSphere a) T) =
      ∑ k ∈ Finset.range (b.particles + 1), canonicalColdUnorderedScoreCoefficient b a T α t ht hShort k
        (closeProbeArcScore b.side A u z) := by
  let F := closeProbeArcScore b.side A u z
  have hF : Measurable F := measurable_closeProbeArcScore b.side hA u z
  have hF₀ (ω : ConfigurationPath 1 b.side) : 0 ≤ F ω :=
    mul_nonneg hz (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  let P := configurationPrefix b.particles b.side (canonicalColdArmClock T t ht hShort)
  let w := prefixTime (canonicalColdArmClock T t ht hShort) u
  let H (x : Configuration b) := ENNReal.ofReal (Real.exp (z * cutProbeCount b A x))
  have hH : Measurable H := ((measurable_cutProbeCount b hA).const_mul z).exp.ennreal_ofReal
  have hEq (ω : ConfigurationPath b.particles b.side) : canonicalColdArcTotalScore b F ω = z * cutProbeCount b A (ω u) := by
    unfold canonicalColdArcTotalScore F closeProbeArcScore cutProbeCount cutFieldSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  rw [← lintegral_canonicalColdArcDensity_expScore_eq_coefficients b a T α t ht hShort hF hF₀,
    ← map_canonicalHalfPathMeasure_coldPrefix_eq_withDensity b a T t ht hShort,
    ← map_canonicalHalfPathMeasure_phase_eq_cutLaw b (.hardSphere a) T hZ w, lintegral_map hH (continuous_eval_const w).measurable]
  have hScore : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (canonicalColdArcTotalScore b F ω))) :=
    (measurable_canonicalColdArcTotalScore b hF).exp.ennreal_ofReal
  rw [lintegral_map hScore (configurationPrefix_continuous b.particles b.side _).measurable]
  apply lintegral_congr
  intro ω
  rw [hEq]
  rfl

end
end BoseEinstein
