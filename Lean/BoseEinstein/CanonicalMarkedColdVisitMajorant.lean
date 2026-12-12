import BoseEinstein.CanonicalMarkedColdSingletonHeatMajorant
import BoseEinstein.MarkedSegmentWiener
import BoseEinstein.LongProbeAnchorGaussian

/-! # A physical localized Gaussian majorant for a one-arc visit -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open MarkedSegment
open scoped ENNReal

noncomputable section

/-- The physical projected singleton arc hits an open observation region
at some time along its entire duration. -/
def coldArcVisit (L : SideLength) (A : Set (Torus L)) : Set (ConfigurationPath 1 L) :=
  {ω | ∃ u : Time, ω u 0 ∈ A}

theorem isOpen_coldArcVisit (L : SideLength) {A : Set (Torus L)} (hA : IsOpen A) :
    IsOpen (coldArcVisit L A) := by
  rw [show coldArcVisit L A = ⋃ u : Time, (fun ω : ConfigurationPath 1 L ↦ ω u 0) ⁻¹' A by
    ext ω
    simp [coldArcVisit]]
  exact isOpen_iUnion (fun u ↦ hA.preimage ((continuous_apply 0).comp (continuous_eval_const u)))

/-- With a single observation region, this weight includes the exact
exponential incidence test by taking the value `exp z - 1` on a visit. -/
def coldArcVisitWeight (L : SideLength) (A : Set (Torus L)) (q : ℝ≥0∞) :
    ConfigurationPath 1 L → ℝ≥0∞ :=
  (coldArcVisit L A).indicator (fun _ ↦ q)

theorem measurable_coldArcVisitWeight (L : SideLength) {A : Set (Torus L)}
    (hA : IsOpen A) (q : ℝ≥0∞) : Measurable (coldArcVisitWeight L A q) :=
  measurable_const.indicator (isOpen_coldArcVisit L hA).measurableSet

private theorem coldArcVisit_ae_liftedDiameter (L : SideLength) (t : ℝ)
    (A : Set (Torus L)) {d : Torus L → ℝ} (hd : ∀ x y, y ∈ A → d x ≤ torusDistance L x y)
    (p : LabelledEndpoints ⟨1, L⟩) (n : Direction ⟨1, L⟩ → ℤ)
    (D : ℝ) (hD : D = max (d (p.1 0)) (d (p.2 0))) (hD₀ : 0 < D) :
    let z := windingDisplacement ⟨1, L⟩ p n
    ∀ᵐ β ∂coordinateBridge 1, bridgeTrajectory ⟨1, L⟩ t ((z, β), p.1) ∈ coldArcVisit L A →
      ∃ u v : Time, D / 2 < liftedSeparation (liftedBridge L t z β) u v := by
  intro z
  filter_upwards [coordinateBridge_endpoints 1] with β hβ hVisit
  obtain ⟨u, hu⟩ := hVisit
  let γ := bridgeTrajectory (⟨1, L⟩ : Box) t ((z, β), p.1)
  have hStart : γ 0 0 = p.1 0 := by
    funext j
    change p.1 0 j + ((0 * z (0, j) + Real.sqrt (2 * t) * β (0, j) 0 : ℝ) :
      AddCircle L.val) = p.1 0 j
    simp [(hβ (0, j)).1]
  have hEnd : γ 1 0 = p.2 0 := by
    funext j
    change p.1 0 j + ((1 * z (0, j) + Real.sqrt (2 * t) * β (0, j) 1 : ℝ) :
      AddCircle L.val) = p.2 0 j
    simpa [z, displaceConfiguration, (hβ (0, j)).2] using
      congrFun (congrFun (displaceConfiguration_windingDisplacement (⟨1, L⟩ : Box) p n) 0) j
  have hLift (s v : Time) : torusDistance L (γ s 0) (γ v 0) ≤
      liftedSeparation (liftedBridge L t z β) s v :=
    (torusDistance_bridgeTrajectory_le_liftedEuclideanSeparation L t p.1 z β s v).trans
      (liftedEuclideanSeparation_le _ _ _)
  change γ u 0 ∈ A at hu
  by_cases h : d (p.2 0) ≤ d (p.1 0)
  · rw [max_eq_left h] at hD
    have hTravel := (hd (p.1 0) (γ u 0) hu).trans (hStart ▸ hLift 0 u)
    exact ⟨0, u, (show D / 2 < d (p.1 0) by linarith).trans_le hTravel⟩
  · rw [max_eq_right (le_of_lt (lt_of_not_ge h))] at hD
    have hTravel := (hd (p.2 0) (γ u 0) hu).trans (hEnd ▸ hLift 1 u)
    exact ⟨1, u, (show D / 2 < d (p.2 0) by linarith).trans_le hTravel⟩

private theorem bridgeEndpointKernel_coldArcVisitWeight_eq (L : SideLength) (t : ℝ)
    {A : Set (Torus L)} (hA : IsOpen A) (q : ℝ≥0∞) (p : LabelledEndpoints ⟨1, L⟩) :
    bridgeEndpointKernel ⟨1, L⟩ t (coldArcVisitWeight L A q) p =
      q * bridgeEndpointKernel ⟨1, L⟩ t (coldArcVisitWeight L A 1) p := by
  unfold bridgeEndpointKernel
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  let γ (β : CoordinatePaths 1) := bridgeTrajectory ⟨1, L⟩ t ((windingDisplacement ⟨1, L⟩ p n, β), p.1)
  let E := γ ⁻¹' coldArcVisit L A
  have hγ : Measurable γ := (continuous_bridgeTrajectory ⟨1, L⟩ t).measurable.comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hE : MeasurableSet E := hγ (isOpen_coldArcVisit L hA).measurableSet
  change _ * (∫⁻ β, E.indicator (fun _ ↦ q) β ∂coordinateBridge 1) =
    q * (_ * ∫⁻ β, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) β ∂coordinateBridge 1)
  rw [lintegral_indicator_const hE, lintegral_indicator_const hE, one_mul]
  ac_rfl

private theorem bridgeEndpointKernel_coldArcVisitWeight_one_le_heat (L : SideLength) (t : ℝ)
    (A : Set (Torus L)) (p : LabelledEndpoints ⟨1, L⟩) :
    bridgeEndpointKernel ⟨1, L⟩ t (coldArcVisitWeight L A 1) p ≤
      freeTorusHeatKernel L t (p.1 0) (p.2 0) := by
  have h := bridgeEndpointKernel_mono_weight (⟨1, L⟩ : Box) t p
    (f := coldArcVisitWeight L A 1) (g := fun _ ↦ 1) (fun ω ↦ by
      by_cases h : ω ∈ coldArcVisit L A <;> simp [coldArcVisitWeight, h])
  rwa [bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one] at h

set_option maxHeartbeats 1400000 in
/-- A visit at any time, including either endpoint, has a physical
all-winding heat majorant and Gaussian decay from both endpoint distances.
The constants are independent of the time, side length and open region. -/
theorem exists_bridgeEndpointKernel_coldArcVisitWeight_le :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧
      ∀ (b : Box) {t : ℝ}, 0 < t → ∀ {A : Set (Torus b.side)}, IsOpen A →
        ∀ (d : Torus b.side → ℝ), (∀ x, 0 ≤ d x) →
          (∀ x y, y ∈ A → d x ≤ torusDistance b.side x y) →
          ∀ (q : ℝ≥0∞) (p : LabelledEndpoints (b.withParticles 1)),
            bridgeEndpointKernel (b.withParticles 1) t (coldArcVisitWeight b.side A q) p ≤
              q * C * coldSingletonLocalizedHeatTest b t
                (fun x ↦ Real.exp (-(2 * c) * d x ^ 2 / t)) p := by
  obtain ⟨c₀, C₀, hc, hC, hTail⟩ := exists_liftedBridgeEndpointMass_diameter_tail
  let A₀ := ENNReal.ofReal ((Real.sqrt 2) ^ 3)
  refine ⟨c₀ / 8, C₀ + A₀, by positivity, ENNReal.add_lt_top.mpr ⟨hC, ENNReal.ofReal_lt_top⟩, ?_⟩
  intro b t ht A hA d hd₀ hd q p
  let L := b.side
  let D := max (d (p.1 0)) (d (p.2 0))
  let e (x : Torus L) := ENNReal.ofReal (Real.exp (-(c₀ / 8) * d x ^ 2 / t))
  let H := freeTorusHeatKernel L (2 * t) (p.1 0) (p.2 0)
  have hSpatial :
      coldSingletonLocalizedHeatTest b t (fun x ↦ Real.exp (-(2 * (c₀ / 8)) * d x ^ 2 / t)) p =
        e (p.1 0) * H * e (p.2 0) := by
    have hSqrt (x : Torus L) : Real.sqrt (Real.exp (-(2 * (c₀ / 8)) * d x ^ 2 / t)) =
        Real.exp (-(c₀ / 8) * d x ^ 2 / t) := by
      rw [show -(2 * (c₀ / 8)) * d x ^ 2 / t = (-(c₀ / 8) * d x ^ 2 / t) * 2 by ring,
        Real.exp_mul, Real.rpow_two, Real.sqrt_sq (Real.exp_nonneg _)]
    unfold coldSingletonLocalizedHeatTest coldLocalizedHeatKernel
    rw [hSqrt, hSqrt, ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal (freeTorusHeatKernel_ne_top L (add_pos ht ht) _ _),
      ← two_mul]
  rw [hSpatial, bridgeEndpointKernel_coldArcVisitWeight_eq L t hA q p, mul_assoc]
  apply mul_le_mul' le_rfl
  by_cases hD : 0 < D
  · let E (z : ConfigurationDisplacement ⟨1, L⟩) :=
      {β | ∃ u v : Time, D / 2 < liftedSeparation (liftedBridge L t z β) u v}
    have hBridge : bridgeEndpointKernel (b.withParticles 1) t (coldArcVisitWeight L A 1) p ≤
        liftedBridgeEndpointMass L t E p := by
      unfold bridgeEndpointKernel liftedBridgeEndpointMass
      apply ENNReal.tsum_le_tsum
      intro n
      let z := windingDisplacement ⟨1, L⟩ p n
      let γ (β : CoordinatePaths 1) := bridgeTrajectory ⟨1, L⟩ t ((z, β), p.1)
      let V := γ ⁻¹' coldArcVisit L A
      have hγ : Measurable γ := (continuous_bridgeTrajectory ⟨1, L⟩ t).measurable.comp
        ((measurable_const.prodMk measurable_id).prodMk measurable_const)
      have hV : MeasurableSet V := hγ (isOpen_coldArcVisit L hA).measurableSet
      change _ * (∫⁻ β, V.indicator (fun _ ↦ (1 : ℝ≥0∞)) β ∂coordinateBridge 1) ≤ _
      rw [lintegral_indicator_const hV, one_mul]
      exact mul_le_mul' le_rfl (measure_mono_ae (coldArcVisit_ae_liftedDiameter L t A hd p n D rfl hD))
    have hSq : d (p.1 0) ^ 2 + d (p.2 0) ^ 2 ≤ 2 * D ^ 2 := by
      have h₁ := pow_le_pow_left₀ (hd₀ (p.1 0)) (show d (p.1 0) ≤ D from le_max_left _ _) 2
      have h₂ := pow_le_pow_left₀ (hd₀ (p.2 0)) (show d (p.2 0) ≤ D from le_max_right _ _) 2
      linarith only [h₁, h₂]
    have hExp : ENNReal.ofReal (Real.exp (-c₀ * (D / 2) ^ 2 / t)) ≤ e (p.1 0) * e (p.2 0) := by
      rw [show e (p.1 0) * e (p.2 0) = ENNReal.ofReal (Real.exp (-(c₀ / 8) * d (p.1 0) ^ 2 / t +
        -(c₀ / 8) * d (p.2 0) ^ 2 / t)) by
          rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ ht.le
      have h := mul_le_mul_of_nonneg_left hSq (show 0 ≤ c₀ / 8 by positivity)
      nlinarith only [h]
    exact hBridge.trans <| (hTail ht (by positivity : 0 ≤ D / 2) L p).trans <|
      (mul_le_mul' (mul_le_mul' (le_self_add : C₀ ≤ C₀ + A₀) hExp) (le_rfl (a := H))).trans_eq (by ac_rfl)
  · have h₁ : d (p.1 0) = 0 := le_antisymm ((le_max_left _ _).trans (le_of_not_gt hD)) (hd₀ _)
    have h₂ : d (p.2 0) = 0 := le_antisymm ((le_max_right _ _).trans (le_of_not_gt hD)) (hd₀ _)
    have hE (x : Torus L) (hx : d x = 0) : e x = 1 := by simp [e, hx]
    rw [hE _ h₁, hE _ h₂, one_mul, mul_one]
    apply (bridgeEndpointKernel_coldArcVisitWeight_one_le_heat L t A p).trans
    apply (freeTorusHeatKernel_le_double_time L ht (p.1 0) (p.2 0)).trans
    apply mul_le_mul' _ (le_rfl (a := H))
    have hDecay : Real.exp (-(torusDistance L (p.1 0) (p.2 0)) ^ 2 / (8 * t)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hDecay)).trans le_add_self

end
end BoseEinstein
