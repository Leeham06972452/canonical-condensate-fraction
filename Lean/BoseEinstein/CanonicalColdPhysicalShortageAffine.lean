import BoseEinstein.CanonicalColdPhysicalTrimmedLaplace
import BoseEinstein.CanonicalColdDiameterAffineMoment

/-! The physical cold shortage using finite Gibbs affine moments of the marked arcs. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

set_option maxHeartbeats 1500000 in
/-- Static cut pressure and the actual geometric Gibbs affine moments
give the cold shortage base without a parent-temperature factorial prefactor. -/
theorem exists_measure_subperiodWitness_shortage_le_cold_of_affinePressure :
    ∃ (C c : ℝ) (G : ℝ≥0∞), 0 < C ∧ 0 < c ∧ G < ∞ ∧
      ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature),
      0 < interactionPartitionFunction b (.hardSphere a) T → ∀ {l r : ℝ},
      0 < l → (hr : 0 < r) → l + r = T.val⁻¹ / 2 → ∀ {m : ℕ}, 0 < m →
      ∀ (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < m)
        (regularity clearance quota Y : ℝ) (anchorCap visitorCap : ℕ) {ε γ : ℝ}, 0 < ε →
      let S := subperiodWitnessSites V hValid
      let radius := torusMeshWidth b.side m
      let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
      radius / 8 < b.side.val / 2 → T.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 ≤ 4 * γ →
      3 * quota ≤ γ / (2 * (ε + C)) * radius ^ 3 →
      γ * (V.card : ℝ) * radius ≤ -canonicalStaticFieldPressure b (.hardSphere a) T
        ((coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)).indicator (fun _ ↦ (1 : ℝ)))
        (-(ε / radius ^ 2)) →
      Y + Real.log 2 ≤ (V.card : ℝ) * quota →
      (∀ k ≤ b.particles, 0 < partitionFunction (hardSphereEigenenergy (b.withParticles (b.particles - k)) a) T) →
      ∀ (d : Torus b.side → ℝ), Measurable d → (∀ x, 0 ≤ d x) →
      (∀ x y, y ∈ U → d x ≤ torusDistance b.side x y) →
      let ψ := fun x ↦ Real.exp (-(c / 4) * d x ^ 2 / r)
      let q := ENNReal.ofReal (Real.exp 4 - 1) * G * ENNReal.ofReal (Real.exp (-c * (radius / 16) ^ 2 / r))
      (∀ k ≤ b.particles, ∀ g : Torus b.side → ColdTorusL2 b.side,
        (∀ x, g x =ᵐ[volume] fun y ↦ (coldLocalizedHeatFeature b.side r ψ y x : ℂ)) →
        (k.factorial : ℝ≥0∞)⁻¹ * q ^ k * ∫⁻ x : Configuration (b.withParticles k),
          ENNReal.ofReal (coldSmearedProductAffineMoment b (b.particles - k) k a T r (fun i ↦ g (x i))) ≤
            ((2 : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal (Real.exp Y)) →
      canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
        {p | ∀ w ∈ V, subperiodFineSiteTest (m := m)
          (canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap quota) p w} ≤
        ENNReal.ofReal (3 * Real.exp (-quota)) ^ V.card := by
  obtain ⟨C, hC, hLaplace⟩ := exists_canonicalColdTrimmedLaplace_of_staticPressure
  obtain ⟨c, G, hc, hG, hMoment⟩ := exists_lintegral_canonicalColdArc_diameterCount_le_affine
  refine ⟨C, c, G, hC, hc, hG, ?_⟩
  intro b a T hZ l r hl hr ht m hm V hValid regularity clearance quota Y anchorCap visitorCap ε γ hε
    S radius U hSide hTemp hReserve hBarrier hY hZBath d hd hNonneg hDist ψ q hAffine
  let μ := canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalSubperiodLiftedMeasure b (.hardSphere a) T hl hr ht hZ
  by_cases hEmpty : V = ∅
  · rw [hEmpty, Finset.card_empty, pow_zero]
    exact prob_le_one
  let N := (V.card : ℝ)
  have hCard : S.card = V.card := card_subperiodWitnessSites V hValid
  have hBarrier' := hBarrier
  rw [← hCard] at hBarrier'
  obtain ⟨η, hηm, hη, hSupport, hCut⟩ := hLaplace b a T hZ hm S hε hTemp hBarrier'
  have hCut' : (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X) ∂canonicalCutLaw b (.hardSphere a) T) ≤
      Real.exp (-(3 * (N * quota))) := by
    refine hCut.trans (Real.exp_le_exp.mpr ?_)
    rw [hCard]
    change -N * (γ / (2 * (ε + C)) * radius ^ 3) ≤ -(3 * (N * quota))
    linarith only [mul_le_mul_of_nonneg_left hReserve (show 0 ≤ N by positivity)]
  have hRadius : 0 ≤ radius := (div_pos b.side.property (Nat.cast_pos.mpr hm)).le
  have hrβ : r < T.val⁻¹ / 2 := by linarith
  have hUm : MeasurableSet U := S.measurableSet_biUnion fun j _ ↦ measurableSet_torusTrimmedMeshCell b.side j _
  have hFull : 0 < partitionFunction (hardSphereEigenenergy b a) T := hZ
  have hM := hMoment b a T hr hrβ hUm (R := radius / 16) (by positivity) d hd hNonneg hDist
    (z := 4) (by norm_num) Y hFull hZBath hAffine
  let test := canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap
    (m := m) quota
  have hEvent : {p | ∀ w ∈ V, subperiodFineSiteTest test p w} = {p | ∀ j ∈ S, test j p} := by
    ext p
    exact (forall_mem_subperiodWitnessSites_iff V hValid test p).symm
  change μ {p | ∀ w ∈ V, subperiodFineSiteTest test p w} ≤ _
  rw [hEvent]
  have hTail := measure_canonicalSubperiodJointSiteShortage_le_exp b T l hr radius regularity clearance
    anchorCap visitorCap a hZ hl ht hrβ hRadius hSide hm S quota (N * quota) (2 * (N * quota)) (3 * (N * quota))
    (by rw [hCard]; dsimp only [N]; linarith) hηm hη hSupport hCut' (z := 4) (M := N * quota) (by norm_num) (by
      rw [show (radius / 8) / 2 = radius / 16 by ring]
      exact hM.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hY)))
  have h3 : (3 : ℝ) ≤ 3 ^ V.card := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr hEmpty))
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-quota * N)) + 2 * ENNReal.ofReal (Real.exp (-quota * N)) := by
      simpa only [show 2 * (N * quota) - 3 * (N * quota) = -quota * N by ring,
        show N * quota - 4 * ((N * quota) / 2) = -quota * N by ring] using hTail
    _ = ENNReal.ofReal (3 * Real.exp (-quota * N)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ← one_add_mul]
      norm_num
    _ ≤ _ := by
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.exp_nat_mul]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm N (-quota)]
      exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

end
end BoseEinstein
