import BoseEinstein.MarkedSegmentWiener

/-!
# Localization at the cut of a marked segment

A bridge whose cut lies in a test region must travel from both endpoints
to that region. The resulting Gaussian factors localize both ends of
the broadened heat-kernel majorant.
-/

namespace BoseEinstein.MarkedSegment

open Filter MeasureTheory Set
open OAI.HardSphere.Wiener
open OAI.HardSphere (CoordinatePaths coordinateBridge coordinateBridge_endpoints)
open scoped ENNReal

noncomputable section

/-- The event of a large lifted diameter and a cut in the inspected region. -/
def localizedDiameter (L : SideLength) (t R : ℝ) (E : Set (Torus L)) (u : Time)
    (X : Configuration ⟨1, L⟩) (z : ConfigurationDisplacement ⟨1, L⟩) :
    Set (CoordinatePaths 1) :=
  {β | bridgeTrajectory ⟨1, L⟩ t ((z, β), X) u 0 ∈ E ∧
    ∃ v w : Time, R < liftedEuclideanSeparation (liftedBridge L t z β) v w}

private theorem localizedDiameter_subset_ae (L : SideLength) (t R : ℝ) (hR : 0 < R)
    (E : Set (Torus L)) (d : Torus L → ℝ)
    (hd : ∀ x y, y ∈ E → d x ≤ torusDistance L x y)
    (p : LabelledEndpoints ⟨1, L⟩) (u : Time) (n : Direction ⟨1, L⟩ → ℤ) :
    ∀ᵐ β ∂coordinateBridge 1,
      β ∈ localizedDiameter L t R E u p.1 (windingDisplacement ⟨1, L⟩ p n) →
        ∃ v w : Time, max (R / 2) (max (d (p.1 0) / 2) (d (p.2 0) / 2)) <
          liftedSeparation (liftedBridge L t (windingDisplacement ⟨1, L⟩ p n) β) v w := by
  let z := windingDisplacement (⟨1, L⟩ : Box) p n
  let q := max (R / 2) (max (d (p.1 0) / 2) (d (p.2 0) / 2))
  have hq : 0 < q := (half_pos hR).trans_le (le_max_left _ _)
  filter_upwards [coordinateBridge_endpoints 1] with β hβ hA
  obtain ⟨hE, v, w, hDiam⟩ := hA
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
  change γ u 0 ∈ E at hE
  change ∃ v w : Time, q < liftedSeparation (liftedBridge L t z β) v w
  rcases le_total (max (d (p.1 0) / 2) (d (p.2 0) / 2)) (R / 2) with hRmax | hRmax
  · have hqR : q = R / 2 := max_eq_left hRmax
    exact ⟨v, w, (show q ≤ R by linarith).trans_lt
      (hDiam.trans_le (liftedEuclideanSeparation_le _ _ _))⟩
  · have hqD : q = max (d (p.1 0) / 2) (d (p.2 0) / 2) := max_eq_right hRmax
    rcases le_total (d (p.2 0) / 2) (d (p.1 0) / 2) with hdmax | hdmax
    · rw [max_eq_left hdmax] at hqD
      have htravel := (hd (p.1 0) (γ u 0) hE).trans (hStart ▸ hLift 0 u)
      exact ⟨0, u, (show q < d (p.1 0) by linarith).trans_le htravel⟩
    · rw [max_eq_right hdmax] at hqD
      have htravel := (hd (p.2 0) (γ u 0) hE).trans (hEnd ▸ hLift 1 u)
      exact ⟨1, u, (show q < d (p.2 0) by linarith).trans_le htravel⟩

/-- The free bridge majorant keeps Gaussian localization at both endpoints.
The function d can be any nonnegative lower bound on the distance to the
region, including a lower bound chosen from the geometry of the tested sites. -/
theorem exists_localizedDiameter_kernel_tail :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧ ∀ {t R : ℝ}, 0 < t → 0 < R →
      ∀ (L : SideLength) (E : Set (Torus L)) (d : Torus L → ℝ),
        (∀ x, 0 ≤ d x) → (∀ x y, y ∈ E → d x ≤ torusDistance L x y) →
        ∀ (u : Time) (p : LabelledEndpoints ⟨1, L⟩),
          liftedBridgeEndpointMass L t (localizedDiameter L t R E u p.1) p ≤
            C * ENNReal.ofReal (Real.exp (-c * R ^ 2 / t)) *
              (ENNReal.ofReal (Real.exp (-c * (d (p.1 0)) ^ 2 / t)) *
                freeTorusHeatKernel L (2 * t) (p.1 0) (p.2 0) *
                ENNReal.ofReal (Real.exp (-c * (d (p.2 0)) ^ 2 / t))) := by
  obtain ⟨c, C, hc, hC, hTail⟩ := exists_liftedBridgeEndpointMass_diameter_tail
  refine ⟨c / 12, C, by positivity, hC, ?_⟩
  intro t R ht hR L E d hd₀ hd u p
  let q := max (R / 2) (max (d (p.1 0) / 2) (d (p.2 0) / 2))
  have hq : 0 ≤ q := (half_pos hR).le.trans (le_max_left _ _)
  have hq0 : R / 2 ≤ q := le_max_left _ _
  have hq1 : d (p.1 0) / 2 ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hq2 : d (p.2 0) / 2 ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  have hSq : R ^ 2 + (d (p.1 0)) ^ 2 + (d (p.2 0)) ^ 2 ≤ 12 * q ^ 2 := by
    have h₀ := pow_le_pow_left₀ hR.le (show R ≤ 2 * q by linarith) 2
    have h₁ := pow_le_pow_left₀ (hd₀ (p.1 0)) (show d (p.1 0) ≤ 2 * q by linarith) 2
    have h₂ := pow_le_pow_left₀ (hd₀ (p.2 0)) (show d (p.2 0) ≤ 2 * q by linarith) 2
    nlinarith only [h₀, h₁, h₂]
  have hDecay :
      Real.exp (-c * q ^ 2 / t) ≤ Real.exp (-(c / 12) * R ^ 2 / t) *
        Real.exp (-(c / 12) * (d (p.1 0)) ^ 2 / t) *
        Real.exp (-(c / 12) * (d (p.2 0)) ^ 2 / t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hs := mul_le_mul_of_nonneg_left hSq (show 0 ≤ c / 12 by positivity)
    have hsum : -c * q ^ 2 ≤ -(c / 12) * (R ^ 2 + (d (p.1 0)) ^ 2 + (d (p.2 0)) ^ 2) := by
      linarith only [hs]
    calc
      _ ≤ (-(c / 12) * (R ^ 2 + (d (p.1 0)) ^ 2 + (d (p.2 0)) ^ 2)) / t :=
        div_le_div_of_nonneg_right hsum ht.le
      _ = _ := by ring
  let A := fun z : ConfigurationDisplacement ⟨1, L⟩ ↦
    {β | ∃ v w : Time, q < liftedSeparation (liftedBridge L t z β) v w}
  have hDom : liftedBridgeEndpointMass L t (localizedDiameter L t R E u p.1) p ≤
      liftedBridgeEndpointMass L t A p := by
    apply ENNReal.tsum_le_tsum
    intro n
    exact mul_le_mul' le_rfl (measure_mono_ae (localizedDiameter_subset_ae L t R hR E d hd p u n))
  apply hDom.trans ((hTail ht hq L p).trans ?_)
  have hBound := ENNReal.ofReal_le_ofReal hDecay
  rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
    ENNReal.ofReal_mul (Real.exp_nonneg _)] at hBound
  exact (mul_le_mul' (mul_le_mul' le_rfl hBound) le_rfl).trans_eq (by ac_rfl)

end
end BoseEinstein.MarkedSegment
