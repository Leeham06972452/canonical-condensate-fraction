import BoseEinstein.ColdNativeShortageMesh
import BoseEinstein.ColdCutSparseEnvelopeBound

/-! The physical shortage tail from attractive sparse pressure and repulsive quarter-cell filling. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere
open scoped ENNReal Classical Topology

noncomputable section

private theorem ofReal_coldCutSectorFugacityRatio_removed (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) (μ : ℝ) {k : ℕ} (hk : k ≤ b.particles) :
    ENNReal.ofReal (coldCutSectorFugacityRatio b v T μ (b.particles - k)) =
      ENNReal.ofReal (Real.exp (-T.val⁻¹ * μ * k)) *
        ((ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
          ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - k)) v T)) := by
  unfold coldCutSectorFugacityRatio
  rw [Nat.cast_sub hk, sub_sub_cancel_left, show μ * -(k : ℝ) / T.val = -T.val⁻¹ * μ * k by
    rw [div_eq_mul_inv]; ring]
  rw [ENNReal.ofReal_div_of_pos hZ, ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.div_eq_inv_mul]
  ac_rfl

set_option maxHeartbeats 2600000 in
/-- For sufficiently short fine-mesh arms, joint shortage of physical marks
has the prescribed geometric rate. The two field inputs are the repulsive
quarter-cell density and an attractive static pressure bound on an enlarged
sparse envelope. The bound is uniform in the finite witness family. -/
theorem exists_eventually_coldWitness_shortage_le_of_sparsePressures
    {envelopeCap attractiveGain pressureDensity quotaDensity : ℝ}
    (hCap : 0 < envelopeCap) (hGain : 0 < attractiveGain)
    (hQuota : 0 < quotaDensity) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature),
      0 < interactionPartitionFunction b (.hardSphere a) T → ∀ {m : ℕ}, 0 < m →
      ∀ (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < m)
        (regularity clearance : ℝ) (anchorCap visitorCap : ℕ) {ε μ density : ℝ}, 0 < ε →
      let S := subperiodWitnessSites V hValid
      let center := fun j : S ↦ torusMeshCenter b.side j.val
      let radius := torusMeshWidth b.side m
      let radiusWide := (Real.pi / 2) * radius
      let r := t * radius ^ 2
      let l := T.val⁻¹ / 2 - r
      let γ := ε * density / 64
      let quota := quotaDensity * radius ^ 3
      1 ≤ radius → radius ^ 2 ≤ T.val⁻¹ → (hr : 0 < r) → 0 < l → r * μ ≤ 1 →
      T.val * ((b.particles : ℝ) / b.side.val ^ 3) * radius ^ 2 ≤ 4 * γ →
      3 * quotaDensity ≤ γ / (2 * (ε + C)) → 2 * Real.log 2 ≤ quota →
      (∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T) →
      (∀ j ≤ b.particles, canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j) ≤
        canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) →
      sparseProbeQuarterActiveDensity b (.hardSphere a) T S ε μ density →
      (∀ x, sparseTorusEnvelopeReal b.side radiusWide center x ≤ envelopeCap / Real.exp 1) →
      T.val * Real.log (staticFieldMaxSectorRatio b (.hardSphere a) T
        (fun x ↦ (attractiveGain / radiusWide ^ 2) * sparseTorusEnvelopeReal b.side radiusWide center x) 1 μ) ≤
          attractiveGain / radiusWide ^ 2 * (pressureDensity * ((V.card : ℝ) * radius ^ 3)) →
      canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
        {p | ∀ w ∈ V, subperiodFineSiteTest (m := m)
          (canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap quota) p w} ≤
        ENNReal.ofReal (3 * Real.exp (-quota)) ^ V.card := by
  obtain ⟨C, c, G, hC, hc, hG, hTail⟩ := exists_measure_coldWitness_shortage_le_of_activeDensity_shiftedCuts
  obtain ⟨H, hH, hMesh⟩ := exists_coldShortageMeshProfile_bounds hc
  obtain ⟨cutoff, hCutoff, hCutoffSmall⟩ := exists_sparseEnvelopeCutSmallness hCap.le hGain
  let D := Real.exp (2 + 1 / (4 * ((c / 8) / 1)))
  let A₀ := D * 6 ^ 3
  let tilt (t : ℝ) := 2 * t ^ 2 * D
  have hD : 0 ≤ D := Real.exp_nonneg _
  have hA₀ : 0 ≤ A₀ := mul_nonneg hD (by norm_num)
  have hTime : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hTilt : Tendsto tilt (𝓝[>] 0) (𝓝 0) := by
    simpa only [tilt, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul] using
      ((hTime.pow 2).const_mul 2).mul_const D
  have hExponent : Tendsto (fun t ↦ 2 * Real.exp 1 * tilt t * pressureDensity) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hTilt.const_mul (2 * Real.exp 1)).mul_const pressureDensity
  refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    hTime.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_coldShortageMesh_charge_le hc hG,
    eventually_coldShortageMesh_graphCost_le hH hA₀ (by positivity : 0 < quotaDensity / 4),
    hTilt.eventually_lt_const hCutoff, hExponent.eventually_lt_const (by positivity : 0 < quotaDensity / 4)]
      with t ht htSmall hCharge hGraph hTiltSmall hExpSmall
  intro b a T hZ m hm V hValid regularity clearance anchorCap visitorCap ε μ density hε
    S center radius radiusWide r l γ quota hR hColdScale hr hl hSlope hThermal hReserve hLog hZj hSupport hActive hBroad hPressure
  let v := Interaction.hardSphere a
  let law := canonicalSubperiodLiftedMeasure b v T l hr
  have htR : r ≤ radius ^ 2 / 2 := by
    exact (mul_le_mul_of_nonneg_right htSmall.le (sq_nonneg radius)).trans_eq (by ring)
  have hClock : l + r = T.val⁻¹ / 2 := sub_add_cancel _ _
  let _ : IsProbabilityMeasure law := isProbabilityMeasure_canonicalSubperiodLiftedMeasure b v T hl hr hClock hZ
  by_cases hV : V.Nonempty
  · have hCard : S.card = V.card := card_subperiodWitnessSites V hValid
    let _ : Nonempty S := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (hCard.symm ▸ Finset.card_pos.mpr hV)
      exact ⟨⟨i, hi⟩⟩
    let U := ⋃ j ∈ S, torusTrimmedMeshCell b.side j (1 / 4)
    let d := coldCoverDistance b.side (2 * radius) center
    let ψ := coldCoverGaussianProfile b.side center (2 * radius) (c / 4) r
    let W := (V.card : ℝ) * radius ^ 3
    let A := D * ((S.card : ℝ) * (6 * radius) ^ 3)
    let M := H / (Real.sqrt (r + r)) ^ 3
    let E := quotaDensity / 4 * W
    obtain ⟨hd, hd₀, hdU, hM, hA, hHeat, hMass, hProfile⟩ := hMesh b.side hm S hr htR
    have hR₀ : 0 < radius := zero_lt_one.trans_le hR
    have hW : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR₀.le _)
    have hGraphBudget : t ^ 2 * M * A + 2 * (t ^ 2 * M) * (t ^ 2 * A) ≤ E := by
      have hMassScale : A = A₀ * W := by
        dsimp only [A, A₀, W]
        rw [hCard]
        ring
      rw [hMassScale]
      exact hGraph.2 hR hW
    have hLogBudget : Real.log 2 ≤ quotaDensity / 2 * W := by
      have hN : (1 : ℝ) ≤ V.card := by exact_mod_cast Finset.card_pos.mpr hV
      have hMassScale : quota ≤ quotaDensity * W := by
        have h := mul_le_mul_of_nonneg_right hN (pow_nonneg hR₀.le 3)
        exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using h) hQuota.le
      linarith only [hLog, hMassScale]
    have hBudget : max E (t ^ 2 * M * A + 2 * (t ^ 2 * M) * (t ^ 2 * A) + E) + Real.log 2 ≤
        (V.card : ℝ) * quota := by
      have hId : quotaDensity * W = (V.card : ℝ) * quota := by dsimp only [W, quota]; ring
      have hMax : max E (t ^ 2 * M * A + 2 * (t ^ 2 * M) * (t ^ 2 * A) + E) ≤ quotaDensity / 2 * W := by
        apply max_le
        · dsimp only [E]; exact mul_le_mul_of_nonneg_right (by linarith only [hQuota]) hW
        · dsimp only [E] at hGraphBudget ⊢; linarith only [hGraphBudget]
      linarith only [hId, hMax, hLogBudget]
    have hTilt₀ : 0 ≤ tilt t := by dsimp only [tilt]; positivity
    have hCutSmall := sparseEnvelopeCutCost_le_half T hR₀ hCap.le hGain hTilt₀ hCutoff.le hCutoffSmall
      (show tilt t ≤ cutoff * min 1 (T.val⁻¹ / radius ^ 2) by
        rw [min_eq_left ((le_div_iff₀ (sq_pos_of_pos hR₀)).mpr (by simpa only [one_mul] using hColdScale)), mul_one]
        exact hTiltSmall.le)
    have hCut (j : ℕ) (hj : j ≤ b.particles) :
        ENNReal.ofReal (coldCutSectorFugacityRatio b v T μ j) *
          (∫⁻ X, ENNReal.ofReal (Real.exp (tilt t * cutFieldSum (b.withParticles j)
            (sparseTorusEnvelopeReal b.side radius center) X)) ∂canonicalCutLaw (b.withParticles j) v T) ≤
            ENNReal.ofReal (Real.exp E) := by
      refine (canonicalHardSphereCut_sparseEnvelope_le b a T hZ hZj μ hSupport center hR₀ hCap hGain hTilt₀
        hBroad hCutSmall hPressure hj).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      have h := mul_le_mul_of_nonneg_right hExpSmall.le hW
      exact (le_of_eq (by ring : 2 * Real.exp 1 * tilt t * (pressureDensity * W) = _)).trans h
    have hEnv {j : ℕ} (u : ℝ) (huBound : u ≤ 2 * t ^ 2) (X : Configuration (b.withParticles j)) :
        u * cutFieldSum (b.withParticles j) (fun x ↦ Real.sqrt (ψ x)) X ≤
          tilt t * cutFieldSum (b.withParticles j) (sparseTorusEnvelopeReal b.side radius center) X := by
      unfold cutFieldSum
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      refine (mul_le_mul_of_nonneg_right huBound (Real.sqrt_nonneg _)).trans ?_
      exact (mul_le_mul_of_nonneg_left (hProfile (X i)) (by positivity)).trans_eq (by dsimp only [tilt]; ring)
    have hFull : (∫⁻ X, ENNReal.ofReal (Real.exp (t ^ 2 * cutFieldSum b (fun x ↦ Real.sqrt (ψ x)) X))
        ∂canonicalCutLaw b v T) ≤ ENNReal.ofReal (Real.exp E) := by
      have h := hCut b.particles le_rfl
      have hSelf : b.withParticles b.particles = b := by cases b; rfl
      have hZv : 0 < interactionPartitionFunction b v T := hZ
      have hFugacity : coldCutSectorFugacityRatio b v T μ b.particles = 1 := by
        simp [coldCutSectorFugacityRatio, hSelf, hZv.ne']
      rw [hFugacity, ENNReal.ofReal_one, one_mul] at h
      change (∫⁻ X, ENNReal.ofReal (Real.exp (tilt t * cutFieldSum b
        (sparseTorusEnvelopeReal b.side radius center) X)) ∂canonicalCutLaw b v T) ≤ _ at h
      refine le_trans (lintegral_mono fun X ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) h
      exact hEnv (j := b.particles) (t ^ 2) (by nlinarith [sq_nonneg t]) X
    have hShifted (k : ℕ) (hk : k ≤ b.particles) :
        let B := b.withParticles (b.particles - k)
        (ENNReal.ofReal (Real.exp (-T.val⁻¹ * μ * k)) *
          ((ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ * ENNReal.ofReal (interactionPartitionFunction B v T))) *
          (∫⁻ X, ENNReal.ofReal (Real.exp ((2 * t ^ 2) * cutFieldSum B (fun x ↦ Real.sqrt (ψ x)) X))
            ∂canonicalCutLaw B v T) ≤ ENNReal.ofReal (Real.exp E) := by
      intro B
      have h := hCut (b.particles - k) (Nat.sub_le _ _)
      rw [ofReal_coldCutSectorFugacityRatio_removed b v T hZ μ hk] at h
      refine le_trans (mul_le_mul' le_rfl (lintegral_mono fun X ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))) h
      exact hEnv (2 * t ^ 2) le_rfl X
    refine hTail b a T hZ hl hr hClock hm V hValid regularity clearance quota anchorCap visitorCap hε
      hThermal (by simpa only [quota, mul_assoc] using mul_le_mul_of_nonneg_right hReserve (pow_nonneg hR₀.le 3))
      (fun j ↦ hSupport j.val (Nat.le_of_lt_succ j.isLt)) hActive d hd hd₀ hdU
      (sq_nonneg t) hGraph.1 hM hA (hCharge hR₀ hSlope) hHeat hMass hBudget
      (fun k _ ↦ hZj (b.particles - k) (Nat.sub_le _ _)) hFull hShifted
  · rw [Finset.not_nonempty_iff_eq_empty.mp hV, Finset.card_empty, pow_zero]
    exact prob_le_one

end
end BoseEinstein
