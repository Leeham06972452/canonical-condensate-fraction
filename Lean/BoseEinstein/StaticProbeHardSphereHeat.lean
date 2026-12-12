import BoseEinstein.StaticProbePerturbationSlope
import BoseEinstein.OpenArmCanonicalPinnedKernel

/-! Compression of the tilted path semigroup to the physical hard-sphere space. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

open private staticProbeKernel staticProbeKernel_measurable staticProbeRowAverage_eq_inner
  staticInteractionWeight_le_one staticInteractionWeight_memLp from BoseEinstein.StaticProbePathOperator
open private measurable_staticInteractionWeight from BoseEinstein.SparseFieldTiltedStationarity
open private norm_staticFieldHalfOccupation_le from BoseEinstein.SparseFieldPressureCanonical

noncomputable section

theorem staticProbePathOperator_mem_bosonic (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {t : ℝ} (ht : 0 < t) (g : BosonicL2 b) :
    staticProbePathOperator b v hw hw₀ ht g.val ∈ bosonicSubmodule b := by
  apply (mem_bosonicSubmodule b _).mpr
  intro σ
  let R := relabelConfiguration b σ
  let A := staticProbePathOperator b v hw hw₀ ht
  let K := staticProbeKernel b v t w
  have hRow := staticProbePathOperator_ae_row b v hw hw₀ ht g.val
  have hR := measurePreserving_relabelConfiguration b σ
  filter_upwards [hRow, hR.quasiMeasurePreserving.ae hRow] with X hX hRX
  change A g.val (fun i ↦ X (σ i)) = A g.val X
  have hEq : R X = fun i ↦ X (σ i) := funext (relabelConfiguration_apply b σ X)
  rw [← hEq]
  change A g.val X = _ at hX
  change A g.val (R X) = _ at hRX
  rw [hX, hRX, ← staticProbeRowAverage_eq_inner, ← staticProbeRowAverage_eq_inner]
  change (∫ Y, K (R X, Y) * g.val Y) = ∫ Y, K (X, Y) * g.val Y
  rw [← hR.integral_comp R.measurableEmbedding (fun Y ↦ K (R X, Y) * g.val Y)]
  apply integral_congr_ae
  have hG := (mem_bosonicSubmodule b g.val).mp g.property σ
  filter_upwards [hG] with Y hY
  have hRel : R Y = fun i ↦ Y (σ i) := funext (relabelConfiguration_apply b σ Y)
  rw [← hRel] at hY
  have hK : K (R X, R Y) = K (X, Y) := by
    simp only [K, staticProbeKernel, R, wholePeriodInteractingFieldKernel_relabel b v t w σ]
  change K (R X, R Y) * g.val (R Y) = K (X, Y) * g.val Y
  rw [hY, hK]

private theorem wholePeriodInteractingFieldKernel_hardSphere_eq_zero_of_not_mem
    (b : Box) (a : {a : ℝ // 0 < a}) {w : Torus b.side → ℝ} (hw : Measurable w)
    {t : ℝ} (ht : 0 < t) (X Y : Configuration b) (hX : X ∉ hardSphereDomain b a.val) :
    wholePeriodInteractingFieldKernel b (.hardSphere a) t w (X, Y) = 0 := by
  let W := staticInteractionWeight b (.hardSphere a) w t
  have hw' := measurable_staticInteractionWeight b (.hardSphere a) hw t
  change bridgeEndpointKernel b t W (X, Y) = _
  have h := bridgeEndpointKernel_eq_mul_pinnedPathWeightMean b ht
    (hw'.comp (measurable_snd : Measurable (Prod.snd : LabelledEndpoints b × ConfigurationPath b.particles b.side → _)))
    (X, Y)
  change bridgeEndpointKernel b t W (X, Y) = bridgeEndpointKernel b t (fun _ ↦ 1) (X, Y) *
    (∫⁻ ω, W ω ∂freePinnedPathLaw b t (X, Y)) at h
  rw [h]
  have hZero : ∫⁻ ω, W ω ∂freePinnedPathLaw b t (X, Y) = 0 := by
    rw [← lintegral_zero (μ := freePinnedPathLaw b t (X, Y))]
    apply lintegral_congr_ae
    filter_upwards [freePinnedPathLaw_endpoints_ae b t (X, Y)] with ω hω
    have hPin : ω 0 = X := congrArg Prod.fst hω
    have hN : ω ∉ staysAllowed b.particles b.side a.val := by
      intro hA
      apply hX
      rw [← HardSphereCompatibility.allowed_eq b a, ← hPin]
      exact hA (Set.mem_range_self (0 : Time))
    simp only [W, staticInteractionWeight, interactionPathWeight, Set.indicator_of_notMem hN, zero_mul]
  rw [hZero, mul_zero]

/-- The weighted path heat maps a bosonic vector to the physical
hard-sphere subspace because killed paths have allowed endpoints. -/
theorem staticProbePathOperator_mem_hardSphere (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {t : ℝ} (ht : 0 < t) (g : BosonicL2 b) :
    (⟨staticProbePathOperator b (.hardSphere a) hw hw₀ ht g.val,
      staticProbePathOperator_mem_bosonic b (.hardSphere a) hw hw₀ ht g⟩ : BosonicL2 b) ∈ hardSphereSubmodule b a.val := by
  apply (mem_hardSphereSubmodule b a.val _).mpr
  filter_upwards [staticProbePathOperator_ae_row b (.hardSphere a) hw hw₀ ht g.val] with X hRow hX
  rw [hRow, ← staticProbeRowAverage_eq_inner]
  simp only [staticProbeKernel, wholePeriodInteractingFieldKernel_hardSphere_eq_zero_of_not_mem b a hw ht X _ hX,
    ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul, integral_zero]

/-- The actual weighted heat restricted to the hard-sphere sector. -/
def staticProbeHardSphereHeat (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {t : ℝ} (ht : 0 < t) : HardSphereL2 b a.val →L[ℂ] HardSphereL2 b a.val :=
  (((staticProbePathOperator b (.hardSphere a) hw hw₀ ht).comp (hardSphereZeroExtension b a)).codRestrict
    (bosonicSubmodule b) (fun g ↦ staticProbePathOperator_mem_bosonic b (.hardSphere a) hw hw₀ ht g.val)).codRestrict
      (hardSphereSubmodule b a.val) (fun g ↦ staticProbePathOperator_mem_hardSphere b a hw hw₀ ht g.val)

theorem staticProbeHardSphereHeat_val (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {t : ℝ} (ht : 0 < t) (g : HardSphereL2 b a.val) :
    (staticProbeHardSphereHeat b a hw hw₀ ht g).val.val =
      staticProbePathOperator b (.hardSphere a) hw hw₀ ht g.val.val := rfl

theorem isSelfAdjoint_staticProbeHardSphereHeat (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    {t : ℝ} (ht : 0 < t) : IsSelfAdjoint (staticProbeHardSphereHeat b a hw hw₀ ht) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_staticProbePathOperator b (.hardSphere a) hw hw₀ ht) f.val.val g.val.val

theorem staticProbeHardSphereHeat_add (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    staticProbeHardSphereHeat b a hw hw₀ (add_pos hl hr) =
      (staticProbeHardSphereHeat b a hw hw₀ hl).comp (staticProbeHardSphereHeat b a hw hw₀ hr) := by
  apply ContinuousLinearMap.ext
  intro g
  apply Subtype.ext
  apply Subtype.ext
  exact DFunLike.congr_fun (staticProbePathOperator_add b (.hardSphere a) hw hw₀ hwC hl hr) g.val.val

end
end BoseEinstein
