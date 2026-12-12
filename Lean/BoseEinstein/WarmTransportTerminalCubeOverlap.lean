import BoseEinstein.WarmTransportEndpointProfileBudgets
import BoseEinstein.WarmTransportProfileRectangle
import BoseEinstein.WarmTransportProfileTaggedLaw
import BoseEinstein.BelowCriticalTerminalKernel

/-! Exact deletion-law overlap on physical warm terminal cubes. -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
  (r reg : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "clearance" => reg ^ (1 / 16 : ℝ)
local notation "mean" => warmTransportTerminalMean b T k v r reg clearance cap visitors
local notation "law" => warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors
local notation "tagged" => wholePeriodCanonicalTerminalDeletion b T k v r reg clearance cap visitors

/-- In density-one units the mass of the averaged law is the exact
tagged deletion mass per unit volume. -/
theorem warmTransportTerminalDeletionLaw_real_univ_eq_tagged_div_volume
    (α q : ℝ) {home U : Set X} (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    (law α q home U 1).real univ = (tagged α q home U univ).toReal / (volume : Measure X).real U := by
  rw [Measure.real_def, warmTransportTerminalDeletionLaw_eq_smul_tagged b T k v r reg clearance cap visitors
    α q home U hHome hU, Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_one, inv_one, one_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, Measure.real_def]
  rfl

set_option maxHeartbeats 1500000 in
/-- On the actual terminal subdivision, the direct Gaussian profile
bound and overlap of the exact deletion laws imply the open-kernel
rectangle. The total-variation convention costs half its mass. -/
theorem canonicalTerminalCubeRectangle_ge_of_warmTerminalDeletionVariation
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (site₁ site₂ : Fin 3 → Fin m) (sub₁ sub₂ : Fin 3 → Fin n)
    {w D : ℝ} (hw₀ : 0 ≤ w) (hw : w < 1 / 2) (hD : 0 < D)
    (hProfile : WarmTerminalProfileBound b T k v r reg cap visitors m n w D)
    {α q edgeError : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hq : 0 < q) (hq₁ : q ≤ 1 / 2) (hr : 0 ≤ r) (hRange : confinementRange v ≤ r)
    (hEdge : 0 < edgeError) (hScale : edgeError ≤ q ^ (4 * (cap + 1)))
    (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    (hMean : ∀ x y, WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors edgeError x y)
    {mass error : ℝ} (hError : 0 ≤ error) :
    let U := torusTerminalCube b.side site₁ w sub₁
    let V := torusTerminalCube b.side site₂ w sub₂
    let H₁ := torusMeshCell b.side site₁
    let H₂ := torusMeshCell b.side site₂
    let P := law α q H₁ U 1
    let Q := law α q H₂ V 1
    let _ : IsFiniteMeasure P := isFiniteMeasure_warmTransportTerminalDeletionLaw_of_nonempty
      b T k v r reg clearance cap visitors hα hZ hq (hq₁.trans (by norm_num)) H₁ U
      (measurableSet_torusMeshCell b.side site₁)
      (uniformInsertedRoot_torusTerminalCube_ne_zero b.side hm hn site₁ sub₁ hw₀ hw) one_pos
    let _ : IsFiniteMeasure Q := isFiniteMeasure_warmTransportTerminalDeletionLaw_of_nonempty
      b T k v r reg clearance cap visitors hα hZ hq (hq₁.trans (by norm_num)) H₂ V
      (measurableSet_torusMeshCell b.side site₂)
      (uniformInsertedRoot_torusTerminalCube_ne_zero b.side hm hn site₂ sub₂ hw₀ hw) one_pos
    mass ≤ P.real univ → mass ≤ Q.real univ →
    (P.toSignedMeasure - Q.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal error →
    let μ := uniformInsertedRoot b.side
    ENNReal.ofReal ((mass - error / 2) / D) * (μ U * μ V) ≤
      ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  intro U V H₁ H₂ P Q hP hQ hMassP hMassQ hTV μ
  have hU := measurableSet_torusTerminalCube b.side site₁ w sub₁
  have hV := measurableSet_torusTerminalCube b.side site₂ w sub₂
  have hU₀ := uniformInsertedRoot_torusTerminalCube_ne_zero b.side hm hn site₁ sub₁ hw₀ hw
  have hV₀ := uniformInsertedRoot_torusTerminalCube_ne_zero b.side hm hn site₂ sub₂ hw₀ hw
  have hVol (site : Fin 3 → Fin m) (sub : Fin 3 → Fin n) :
      (volume : Measure X) (torusTerminalCube b.side site w sub) ≠ 0 := by
    rw [volume_torusTerminalCube b.side hm hn site sub hw₀ hw.le]
    exact (ENNReal.ofReal_pos.mpr (pow_pos (torusTerminalCubeWidth_pos b.side hm hn hw) _)).ne'
  let _ : IsProbabilityMeasure (terminalEndpointMeasure (volume : Measure X) U) :=
    isProbabilityMeasure_terminalEndpointMeasure volume (hVol site₁ sub₁)
  let _ : IsProbabilityMeasure (terminalEndpointMeasure (volume : Measure X) V) :=
    isProbabilityMeasure_terminalEndpointMeasure volume (hVol site₂ sub₂)
  have hqOne : q ≤ 1 := hq₁.trans (by norm_num)
  have hMeas₁ := measurable_wholePeriodCanonicalTerminalProfile_joint b T k v r reg clearance cap visitors q H₁
    (measurableSet_torusMeshCell b.side site₁)
  have hMeas₂ := measurable_wholePeriodCanonicalTerminalProfile_joint b T k v r reg clearance cap visitors q H₂
    (measurableSet_torusMeshCell b.side site₂)
  obtain ⟨hInt₁,hMean₁⟩ := warmTransportTerminalDensity_integrable b T k v r reg clearance cap visitors
    hq hqOne hα hZ H₁ one_pos hMeas₁ (terminalEndpointMeasure volume U)
  obtain ⟨hInt₂,hMean₂⟩ := warmTransportTerminalDensity_integrable b T k v r reg clearance cap visitors
    hq hqOne hα hZ H₂ one_pos hMeas₂ (terminalEndpointMeasure volume V)
  have hMarg (x y : X) :=
    wholePeriodCanonicalPositiveMarginals_of_supportedMean b T k v r reg clearance cap visitors
      x y hRange hr hEdge hq hq₁ hScale hSmall (hMean x y)
  have h := canonicalTerminalRectangle_ge_of_wholePeriodRemainderTransport_of_marginals b T k v r reg clearance
    cap visitors hα hα₁ hZ q hU hV hU₀ hV₀ (fun x _ y _ ↦ ⟨hMarg x y,hMarg y x⟩) H₁ H₂
    (hMeas₁.ennreal_toReal.div_const 1) (hMeas₂.ennreal_toReal.div_const 1)
    (warmTransportTerminalDensity_nonneg b T k v r reg clearance cap visitors q H₁ zero_le_one)
    (warmTransportTerminalDensity_nonneg b T k v r reg clearance cap visitors q H₂ zero_le_one)
    one_pos hD
    (fun x _ p ↦ (ofReal_mul_warmTransportTerminalDensity b T k v r reg clearance cap visitors hq hqOne H₁ one_pos
      (p, x)).le)
    (fun y _ p ↦ (ofReal_mul_warmTransportTerminalDensity b T k v r reg clearance cap visitors hq hqOne H₂ one_pos
      (p, y)).le)
    P Q P Q le_rfl le_rfl (εF := 0) (εG := 0) le_rfl le_rfl hError hMassP hMassQ
    hInt₁ hInt₂ hMean₁ hMean₂ (hProfile α q 1 hq hqOne one_pos site₁ sub₁)
    (hProfile α q 1 hq hqOne one_pos site₂ sub₂) ?_ ?_ hTV
  · simpa only [sub_zero, one_mul] using h
  · change SignedMeasure.totalVariation
      (((wholePeriodCanonicalRemainderReference b T k v α).withDensityᵥ (mean q H₁ U 1)) -
        P.toSignedMeasure) univ ≤ ENNReal.ofReal 0
    rw [← warmTransportTerminalDeletionLaw_toSignedMeasure b T k v r reg clearance cap visitors hq hqOne
      α H₁ U one_pos hMeas₁ hInt₁ hMean₁]
    change (P.toSignedMeasure - P.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal 0
    rw [sub_self, SignedMeasure.totalVariation_zero, ENNReal.ofReal_zero]
    exact le_rfl
  · change SignedMeasure.totalVariation
      (((wholePeriodCanonicalRemainderReference b T k v α).withDensityᵥ (mean q H₂ V 1)) -
        Q.toSignedMeasure) univ ≤ ENNReal.ofReal 0
    rw [← warmTransportTerminalDeletionLaw_toSignedMeasure b T k v r reg clearance cap visitors hq hqOne
      α H₂ V one_pos hMeas₂ hInt₂ hMean₂]
    change (Q.toSignedMeasure - Q.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal 0
    rw [sub_self, SignedMeasure.totalVariation_zero, ENNReal.ofReal_zero]
    exact le_rfl

end
end BoseEinstein
