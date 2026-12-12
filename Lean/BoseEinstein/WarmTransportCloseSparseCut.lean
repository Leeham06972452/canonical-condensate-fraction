import BoseEinstein.WarmTransportCloseProbeTail

/-! Joint endpoint separation from the physical sparse cut bound at positive temperature. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal Topology

noncomputable section

set_option maxHeartbeats 2100000 in
/-- A fixed positive band of admissible bridge durations gives a uniform
clearance threshold from the physical shifted sparse occupation estimate.
The endpoint coefficient bound is derived for both repulsive interactions. -/
theorem exists_eventually_warmTransportPhaseClosePairs_le_of_shiftedCut
    {t Rmax cut massDensity : ℝ} (ht : 0 < t) (hCut : 0 < cut)
    (hMass : 0 ≤ massDensity) {p : ℝ≥0∞} (hp : 0 < p) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (b : Box) (v : Interaction) (T : Temperature) (μ : ℝ),
      μ ≤ 1 → 1 ≤ b.side.val → 16 * t ≤ b.side.val ^ 2 → t + t < T.val⁻¹ / 2 →
      0 < interactionPartitionFunction b v T →
      (∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T) →
      ∀ {m : ℕ}, 0 < m → 2 ≤ torusMeshWidth b.side m → torusMeshWidth b.side m ≤ Rmax →
      ∀ (S : Finset (Child m)) [Nonempty S],
      (let r := torusMeshWidth b.side m
       ∀ k ≤ b.particles, ∀ charge ∈ Icc (0 : ℝ) cut,
        ENNReal.ofReal (canonicalShiftedRemovalActivity b v T μ k) *
          (∫⁻ X, ENNReal.ofReal (Real.exp (charge * cutFieldSum (b.withParticles (b.particles - k))
            (sparseTorusEnvelopeReal b.side r (fun i : S ↦ torusMeshCenter b.side i.val)) X))
              ∂canonicalCutLaw (b.withParticles (b.particles - k)) v T) ≤
          ENNReal.ofReal (Real.exp (2 * Real.exp 1 * charge * (massDensity * ((S.card : ℝ) * r ^ 3))))) →
      ∀ (α : Icc (0 : ℝ) 1) (phase : Time),
      canonicalMarkedLoopMeasure b v T α {z | ∀ i ∈ S, canonicalPhaseClosePair b phase
        (warmTransportOpenSiteBall b (torusMeshWidth b.side m) (torusMeshCenter b.side i))
        (u ^ (1 / 16 : ℝ)) (canonicalLoopHalfPath b T false z.1)} ≤ p ^ S.card := by
  obtain ⟨c, hc, C, hC, hTail⟩ := exists_eventually_warmTransportPhaseClosePairs_le_of_probeKernel ht
  obtain ⟨H, hH, hGaussian⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let h := 4 * t + 4 * t
  have hh : 0 < h := by dsimp only [h]; positivity
  let K := max 1 h
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let D := Real.exp (202 + 1 / (4 * (((2 * c) / 2) / K)))
  have hD : 0 < D := Real.exp_pos _
  let M := H / Real.sqrt (h + h) ^ 3
  have hM : 0 ≤ M := div_nonneg hH (by positivity)
  let δ := min (1 / 2 : ℝ) (cut / (2 * D))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hCut (by positivity))
  have hδ₁ : δ ≤ 1 / 2 := min_le_left _ _
  have hδCut : 2 * δ * D ≤ cut := by
    have hBound : δ * (2 * D) ≤ cut :=
      (le_div_iff₀ (show 0 < 2 * D by positivity)).mp (min_le_right _ _)
    linarith only [hBound, show δ * (2 * D) = 2 * δ * D by ring]
  let A := D * (6 * Rmax) ^ 3
  let B := massDensity * Rmax ^ 3
  let Y := δ * M * A + 2 * (δ * M) * (δ * A) + 2 * Real.exp 1 * (2 * δ * D) * B
  let q (u : ℝ) := ENNReal.ofReal (u ^ (1 / 200 : ℝ)) * C
  have hq (u : ℝ) : q u ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC
  have hqLim : Tendsto (fun u ↦ (q u).toReal) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 200 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    rw [Real.zero_rpow (by norm_num : (1 / 200 : ℝ) ≠ 0)] at h
    refine (by simpa only [zero_mul] using h.mul_const C.toReal : Tendsto
      (fun u : ℝ ↦ u ^ (1 / 200 : ℝ) * C.toReal) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with u hu
    simp only [q, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (mem_Ioi.mp hu).le _)]
  have hSmall : ∀ᶠ u : ℝ in 𝓝[>] 0, Real.exp (t + t) * (q u).toReal < δ / 2 := by
    have h := hqLim.const_mul (Real.exp (t + t))
    rw [mul_zero] at h
    exact (tendsto_order.1 h).2 _ (half_pos hδ)
  filter_upwards [hTail Y hp, hSmall] with u hu hqSmall
  intro b v T μ hμ hSide hhSide htShort hZ hBath m hm hWidth hMax S hS hShift α phase
  let r := torusMeshWidth b.side m
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) hWidth
  have hScale : h ≤ K * r ^ 2 := (le_max_right _ _).trans
    (le_mul_of_one_le_right hK.le (one_le_pow₀ (le_trans (by norm_num) hWidth)))
  have ht₂ : 0 < t + t := add_pos ht ht
  have hCharge : ENNReal.ofReal (Real.exp ((t + t) * μ)) * q u ≤
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal δ := by
    have hExp : Real.exp ((t + t) * μ) ≤ Real.exp (t + t) := Real.exp_le_exp.mpr
      (mul_le_of_le_one_right ht₂.le hμ)
    calc
      _ ≤ ENNReal.ofReal (Real.exp (t + t)) * q u := mul_le_mul' (ENNReal.ofReal_le_ofReal hExp) le_rfl
      _ = ENNReal.ofReal (Real.exp (t + t) * (q u).toReal) := by
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal (hq u)]
      _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal hqSmall.le
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
        div_eq_mul_inv, mul_comm]
  have hHeat (x y : Torus b.side) : freeTorusHeatKernel b.side (h + h) x y ≤ ENNReal.ofReal M := by
    refine (hGaussian b.side (add_pos hh hh) (by dsimp only [h]; linarith only [hhSide]) x y).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hBudget : δ * M * (D * ((S.card : ℝ) * (6 * r) ^ 3)) +
      2 * (δ * M) * (δ * (D * ((S.card : ℝ) * (6 * r) ^ 3))) +
      2 * Real.exp 1 * (2 * δ * D) * (massDensity * ((S.card : ℝ) * r ^ 3)) ≤ (S.card : ℝ) * Y := by
    have hA : D * ((S.card : ℝ) * (6 * r) ^ 3) ≤ (S.card : ℝ) * A := by
      rw [show D * ((S.card : ℝ) * (6 * r) ^ 3) = (S.card : ℝ) * (D * (6 * r) ^ 3) by ring]
      dsimp only [A]
      gcongr
    have hB : massDensity * ((S.card : ℝ) * r ^ 3) ≤ (S.card : ℝ) * B := by
      rw [show massDensity * ((S.card : ℝ) * r ^ 3) = (S.card : ℝ) * (massDensity * r ^ 3) by ring]
      dsimp only [B]
      gcongr
    calc
      _ ≤ δ * M * ((S.card : ℝ) * A) + 2 * (δ * M) * (δ * ((S.card : ℝ) * A)) +
            2 * Real.exp 1 * (2 * δ * D) * ((S.card : ℝ) * B) := by gcongr
      _ = (S.card : ℝ) * Y := by dsimp only [Y]; ring
  refine hu b v T hSide (by linarith only [ht, hhSide]) hZ htShort hm hWidth S ?_ α phase
  exact coldNativeUpperSiteDegreeBounds_of_shiftedCut b v T S ht₂
    (htShort.trans (half_lt_self (inv_pos.mpr T.property))) hh (by positivity : 0 < 2 * c)
    hK hh hr hScale 202 μ (q u) hδ.le hδ₁ hM hCharge hHeat hZ hBath
    (fun k hk ↦ hShift k hk (2 * δ * D) ⟨by positivity, hδCut⟩) hBudget

end
end BoseEinstein
