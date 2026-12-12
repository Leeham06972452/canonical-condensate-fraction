import BoseEinstein.CanonicalColdDiameterKernel
import BoseEinstein.WarmRoundedCanonicalMarkShortage
import BoseEinstein.CanonicalProbeEscapeTail

/-! A localized Gaussian kernel for a path visiting a probe before a long move. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener MarkedSegment
open scoped ENNReal Classical

open private coldArcVisit_ae_liftedDiameter from BoseEinstein.CanonicalMarkedColdVisitMajorant

noncomputable section

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000 in
/-- A visit at any time supplies the endpoint localization of the
Gaussian bridge mass of a prescribed large move. -/
theorem exists_bridgeEndpointKernel_visit_and_longMove_le :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ (b : Box) {t : ℝ}, 0 < t →
      ∀ {A : Set (Torus b.side)} {W : Set (ConfigurationPath 1 b.side)}, MeasurableSet W →
      W ⊆ coldArcVisit b.side A → ∀ {R : ℝ}, 0 ≤ R →
      (∀ ω ∈ W, ∃ u v : Time, R < torusDistance b.side (ω u 0) (ω v 0)) →
      ∀ (d : Torus b.side → ℝ), (∀ x, 0 ≤ d x) → (∀ x y, y ∈ A → d x ≤ torusDistance b.side x y) →
      ∀ (q : ℝ≥0∞) (p : LabelledEndpoints (b.withParticles 1)),
        bridgeEndpointKernel (b.withParticles 1) t
          (W.indicator (fun _ ↦ q)) p ≤
          q * C * ENNReal.ofReal (Real.exp (-c * R ^ 2 / t)) *
            coldSingletonLocalizedHeatTest b t (fun x ↦ Real.exp (- (c / 4) * d x ^ 2 / t)) p := by
  obtain ⟨c₀, C, hc₀, hC, hTail⟩ := exists_liftedBridgeEndpointMass_diameter_tail
  refine ⟨c₀ / 2, C, by positivity, hC, ?_⟩
  intro b t ht A W hW hVisit R hR hMove d hd₀ hd q p
  let B := b.withParticles 1
  let L := b.side
  let D := max (d (p.1 0)) (d (p.2 0))
  let M := max R (D / 2)
  let E (z : ConfigurationDisplacement B) :=
    {β | ∃ u v : Time, M < liftedSeparation (liftedBridge L t z β) u v}
  have hKernel : bridgeEndpointKernel B t (W.indicator (fun _ ↦ q)) p ≤ q * liftedBridgeEndpointMass L t E p := by
    unfold bridgeEndpointKernel liftedBridgeEndpointMass
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    let z := windingDisplacement B p n
    let γ (β : CoordinatePaths 1) := bridgeTrajectory B t ((z, β), p.1)
    let V := γ ⁻¹' W
    have hγ : Measurable γ := (continuous_bridgeTrajectory B t).measurable.comp
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    have hV : MeasurableSet V := hγ hW
    have hTravel : ∀ᵐ β ∂coordinateBridge 1, β ∈ V → β ∈ E z := by
      by_cases hM : D / 2 ≤ R
      · filter_upwards with β hβ
        obtain ⟨s, u, hdu⟩ := hMove _ hβ
        have hLift : torusDistance L (γ β s 0) (γ β u 0) ≤ liftedSeparation (liftedBridge L t z β) s u :=
          (torusDistance_bridgeTrajectory_le_liftedEuclideanSeparation L t p.1 z β s u).trans
            (liftedEuclideanSeparation_le _ _ _)
        refine ⟨s, u, ?_⟩
        rw [show M = R from max_eq_left hM]
        exact hdu.trans_le hLift
      · have hMD : R ≤ D / 2 := le_of_lt (lt_of_not_ge hM)
        have hD : 0 < D := by linarith only [hR, lt_of_not_ge hM]
        filter_upwards [coldArcVisit_ae_liftedDiameter L t A hd p n D rfl hD] with β hβ hIn
        change ∃ s u : Time, M < liftedSeparation (liftedBridge L t z β) s u
        rw [show M = D / 2 from max_eq_right hMD]
        exact hβ (hVisit hIn)
    change displacementPDF B t z * (∫⁻ β, V.indicator (fun _ ↦ q) β ∂coordinateBridge 1) ≤
      q * (displacementPDF B t z * coordinateBridge 1 (E z))
    rw [lintegral_indicator_const hV, ← mul_assoc, mul_comm (displacementPDF B t z) q, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono_ae hTravel))
  have hM₀ : 0 ≤ M := hR.trans (le_max_left _ _)
  have hSq₁ : R ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hR (le_max_left _ _) _
  have hSq₂ : d (p.1 0) ^ 2 + d (p.2 0) ^ 2 ≤ 8 * M ^ 2 := by
    have hdM : D ≤ 2 * M := by linarith only [show D / 2 ≤ M from le_max_right _ _]
    have h₁ := pow_le_pow_left₀ (hd₀ (p.1 0)) ((le_max_left (d (p.1 0)) (d (p.2 0))).trans hdM) 2
    have h₂ := pow_le_pow_left₀ (hd₀ (p.2 0)) ((le_max_right (d (p.1 0)) (d (p.2 0))).trans hdM) 2
    nlinarith only [h₁, h₂]
  let F (x : Torus L) := Real.exp (-(c₀ / 16) * d x ^ 2 / t)
  let G := Real.exp (-(c₀ / 2) * R ^ 2 / t)
  let H := freeTorusHeatKernel L (2 * t) (p.1 0) (p.2 0)
  have hExp : ENNReal.ofReal (Real.exp (-c₀ * M ^ 2 / t)) ≤
      ENNReal.ofReal G * (ENNReal.ofReal (F (p.1 0)) * ENNReal.ofReal (F (p.2 0))) := by
    dsimp only [F, G]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, ← Real.exp_add, ← add_div, ← add_div]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right _ ht.le))
    nlinarith only [mul_le_mul_of_nonneg_left hSq₁ hc₀.le, mul_le_mul_of_nonneg_left hSq₂ hc₀.le]
  have hSpatial : coldSingletonLocalizedHeatTest b t (fun x ↦ Real.exp (- (c₀ / 2 / 4) * d x ^ 2 / t)) p =
      ENNReal.ofReal (F (p.1 0)) * H * ENNReal.ofReal (F (p.2 0)) := by
    have hSqrt (x : Torus L) : Real.sqrt (Real.exp (- (c₀ / 2 / 4) * d x ^ 2 / t)) = F x := by
      rw [show - (c₀ / 2 / 4) * d x ^ 2 / t = (-(c₀ / 16) * d x ^ 2 / t) * 2 by ring,
        Real.exp_mul, Real.rpow_two, Real.sqrt_sq (Real.exp_nonneg _)]
    unfold coldSingletonLocalizedHeatTest coldLocalizedHeatKernel
    rw [hSqrt, hSqrt, ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal (freeTorusHeatKernel_ne_top L (add_pos ht ht) _ _),
      ← two_mul]
  have hBound : liftedBridgeEndpointMass L t E p ≤ C * ENNReal.ofReal (Real.exp (-c₀ * M ^ 2 / t)) * H :=
    hTail ht hM₀ L p
  refine hKernel.trans ((mul_le_mul' le_rfl hBound).trans ?_)
  rw [hSpatial]
  exact (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hExp) le_rfl)).trans_eq (by dsimp only [G]; ac_rfl)

/-- The true physical escape test has exponentially small pinned mass
with a sparse spatial envelope at both ends of the same chronological half. -/
theorem exists_bridgeEndpointKernel_warmQuarterEscape_le :
    ∃ a c : ℝ, ∃ C : ℝ≥0∞, 0 < a ∧ 0 < c ∧ C ≠ ∞ ∧
      ∀ (b : Box) {s : ℝ}, 0 < s → ∀ {m : ℕ}, 0 < m →
      ∀ (S : Finset (Child m)) [Nonempty S],
      let r := torusMeshWidth b.side m
      let D := warmMarkQuarterUnion b.side S
      let A := ⋃ j ∈ S, warmMarkHalfCore b.side j
      let E := canonicalProbeEscapeEvent b.side D A
      let ψ := coldCoverGaussianProfile b.side (fun i : S ↦ torusMeshCenter b.side i.val) (2 * r) c s
      ∀ e : LabelledEndpoints (b.withParticles 1),
        bridgeEndpointKernel (b.withParticles 1) s
          (fun ω ↦ ENNReal.ofReal (Real.exp (E.indicator (1 : ConfigurationPath 1 b.side → ℝ) ω) - 1)) e ≤
            (C * ENNReal.ofReal (Real.exp (-a * r ^ 2 / s))) * coldSingletonLocalizedHeatTest b s ψ e := by
  obtain ⟨c, C, hc, hC, hKernel⟩ := exists_bridgeEndpointKernel_visit_and_longMove_le
  let q := ENNReal.ofReal (Real.exp 1 - 1)
  refine ⟨c / 256, c / 4, q * C, by positivity, by positivity,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.ne, ?_⟩
  intro b s hs m hm S hS r D A E ψ e
  let z (i : S) := torusMeshCenter b.side i.val
  let U := coldCoverRegion b.side (2 * r) z
  let d := coldCoverDistance b.side (2 * r) z
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hA : MeasurableSet A := S.measurableSet_biUnion fun j _ ↦ measurableSet_torusTrimmedMeshCell b.side j _
  have hE : MeasurableSet E := measurableSet_canonicalProbeEscapeEvent _ (measurableSet_warmMarkQuarterUnion _ S) hA
  have hMove (ω : ConfigurationPath 1 b.side) (hω : ω ∈ E) :
      ∃ u : Time, ω u 0 ∈ D ∧ r / 16 < torusDistance b.side (ω u 0) (ω 1 0) := by
    have hLabel : (0 : Fin 1) ∈ canonicalProbeEscapingLabels (⟨1, b.side⟩ : Box) D A ω := by
      simp only [canonicalProbeEscapingLabels, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hω
    refine canonicalProbeEscapingLabel_has_longMove (⟨1, b.side⟩ : Box) (fun x hx y hy ↦ ?_) ω hLabel
    have h := warmMarkQuarterUnion_clearance b.side hm S hx hy
    linarith only [h, hr]
  have hVisit : E ⊆ coldArcVisit b.side U := by
    intro ω hω
    obtain ⟨u, hu, _⟩ := hMove ω hω
    obtain ⟨i, hi, hNear⟩ := warmMarkQuarterUnion_cover b.side hm S hu
    exact ⟨u, ⟨⟨i, hi⟩, hNear.trans_lt (by linarith only [hr])⟩⟩
  have hRare : ∀ ω ∈ E, ∃ u v : Time, r / 16 < torusDistance b.side (ω u 0) (ω v 0) := by
    intro ω hω
    obtain ⟨u, _, hd⟩ := hMove ω hω
    exact ⟨u, 1, hd⟩
  have hScore (ω : ConfigurationPath 1 b.side) :
      ENNReal.ofReal (Real.exp (E.indicator (1 : ConfigurationPath 1 b.side → ℝ) ω) - 1) =
        E.indicator (fun _ ↦ q) ω := by
    by_cases hω : ω ∈ E <;> simp [q, hω]
  simp_rw [hScore]
  have hExp : -c * (r / 16) ^ 2 / s = -(c / 256) * r ^ 2 / s := by ring
  dsimp only [ψ, coldCoverGaussianProfile]
  have h := hKernel b hs hE hVisit (show 0 ≤ r / 16 by positivity) hRare
    d (coldCoverDistance_nonneg _ _ _) (coldCoverDistance_le_torusDistance _ _ _) q e
  rw [hExp] at h
  exact h

end
end BoseEinstein
