import BoseEinstein.CanonicalColdTrimmedLaplace
import BoseEinstein.CanonicalColdShortArmScale

/-! Physical cold shortage from the static pressure barrier on the inner mesh probes. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private coldStaticField_measurable coldStaticField_nonneg from BoseEinstein.StaticProbePhysicalPressure

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem continuous_of_coldProbeLift (L : SideLength) {η : Torus L → ℝ}
    (h : Continuous (coldProbeLift L η)) : Continuous η := by
  have hp : IsOpenQuotientMap (fun y : Fin 3 → ℝ ↦ fun j ↦ (y j : AddCircle L.val)) :=
    IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
  exact hp.continuous_comp_iff.mp h

set_option maxHeartbeats 1650000 in
/-- One choice of physical duration works for all witness families once
their static pressure barrier and normalized factorial prefactor are controlled. -/
theorem exists_measure_subperiodWitness_shortage_le_cold_of_pressure {D q : ℝ}
    (hD : 0 ≤ D) (hq : 0 < q) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature),
      0 < interactionPartitionFunction b (.hardSphere a) T → ∀ {l r : ℝ},
      0 < l → (hr : 0 < r) → l + r = T.val⁻¹ / 2 → ∀ {m : ℕ}, 0 < m →
      ∀ (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < m)
        (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ) {ε γ : ℝ},
      0 < ε → radius = torusMeshWidth b.side m → radius / 8 < b.side.val / 2 → r ≤ t₀ * radius ^ 2 →
      (∀ k, canonicalHalfFactorialPathMeasure b (.hardSphere a) T k ≤
        ENNReal.ofReal D ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) →
      T.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 ≤ 4 * γ →
      3 * q ≤ γ / (2 * (ε + C)) →
      γ * (V.card : ℝ) * radius ≤ -canonicalStaticFieldPressure b (.hardSphere a) T
        ((coldProbeHalfRegion b.side (subperiodWitnessSites V hValid) (torusMeshCenter b.side) (radius / 4)).indicator
          (fun _ ↦ (1 : ℝ))) (-(ε / radius ^ 2)) →
      (∀ (w : Torus b.side → ℝ) (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x)
        (u : hilbertFormDomain b (.hardSphere a)), HasDerivWithinAt (staticProbePathDiagonal b (.hardSphere a)
          hw.measurable hw₀ (formEmbedding b (.hardSphere a) u))
          (-(quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val) + ∫ X,
            cutFieldSum b w X * ‖(formEmbedding b (.hardSphere a) u).val X‖ ^ 2)) (Ici 0) 0) →
      canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
        {p | ∀ w ∈ V, subperiodFineSiteTest (m := m)
          (canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap
            (q * radius ^ 3)) p w} ≤ ENNReal.ofReal (3 * Real.exp (-(q * radius ^ 3))) ^ V.card := by
  obtain ⟨C, hC, hLaplace⟩ := exists_canonicalColdTrimmedLaplace_of_diagonals
  obtain ⟨t₀, ht₀, hShortage⟩ := exists_measure_subperiodWitness_shortage_le_cold_of_duration hD hq
  refine ⟨C, t₀, hC, ht₀, ?_⟩
  intro b a T hZ l r hl hr ht m hm V hValid radius regularity clearance anchorCap visitorCap ε γ hε
    hWidth hSide hTime hDom hTemp hDensity hBarrier hShortTime
  subst radius
  let radius := torusMeshWidth b.side m
  let S := subperiodWitnessSites V hValid
  let field := ε / radius ^ 2
  have hRadius : 0 < radius := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hCard : S.card = V.card := card_subperiodWitnessSites V hValid
  have hBarrier' : γ * (S.card : ℝ) * radius ≤ -canonicalStaticFieldPressure b (.hardSphere a) T
      ((coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)).indicator
        (fun _ ↦ (1 : ℝ))) (-field) := by
    rw [hCard]
    exact hBarrier
  obtain ⟨η, hηm, hη, hSupport, hCutLaplace⟩ := hLaplace b a T hZ hm S hε hTemp hBarrier' (by
    intro η hMeas hSmooth hη hGrad hPlateau hSupport
    dsimp only
    intro i
    let s := coldCutGibbsTrial b a T hMeas hSmooth hη (div_nonneg hC.le (sq_nonneg radius)) hGrad zero_le_one hZ
    let u := s.state i
    let w (x : Torus b.side) := field * η x ^ 2
    have hw : Continuous w := ((continuous_of_coldProbeLift b.side hSmooth.continuous).pow 2).const_mul field
    have hw₀ (x : Torus b.side) : 0 ≤ w x := coldStaticField_nonneg
      (η := η) (div_nonneg hε.le (sq_nonneg radius)) x
    have hField (X : Configuration b) : cutFieldSum b w X = field * cutFieldSum b (fun x ↦ η x ^ 2) X := by
      unfold cutFieldSum w
      rw [Finset.mul_sum]
    have hD := hShortTime w hw hw₀ u
    simp_rw [hField, mul_assoc, integral_const_mul] at hD
    exact hD)
  refine hShortage b a T hZ hl hr ht hm V hValid radius regularity clearance anchorCap visitorCap
    rfl hSide hTime hDom ⟨η, hηm, hη, hSupport, hCutLaplace.trans ?_⟩
  apply Real.exp_le_exp.mpr
  rw [hCard]
  have hCost : 0 ≤ (V.card : ℝ) * radius ^ 3 := by positivity
  linarith only [mul_le_mul_of_nonneg_right hDensity hCost,
    show (-(V.card : ℝ)) * (γ / (2 * (ε + C)) * radius ^ 3) =
      -(γ / (2 * (ε + C)) * ((V.card : ℝ) * radius ^ 3)) by ring,
    show (-(V.card : ℝ)) * (3 * (q * radius ^ 3)) = -(3 * q * ((V.card : ℝ) * radius ^ 3)) by ring]

end
end BoseEinstein
