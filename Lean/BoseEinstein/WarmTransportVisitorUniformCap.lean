import BoseEinstein.WarmTransportVisitorCanonicalDomination
import BoseEinstein.UniformRootContact
import BoseEinstein.CanonicalMarkedColdPrefix

/-! A polynomial cap for physical warm visitors, uniform in the box. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private volume_torus_univ from BoseEinstein.UniformRootContact

noncomputable section

private theorem free_halfVisitor_le_atMax (L : SideLength) {t tMax R : ℝ}
    (ht : 0 < t) (hT : t ≤ tMax) (x : Torus L) :
    freePathLaw 1 L t {p | pathVisitsBall L R x 0 p} ≤
      freePathLaw 1 L tMax {p | pathVisitsBall L R x 0 p} := by
  rcases hT.eq_or_lt with rfl | hT
  · exact le_rfl
  let E := {p : ConfigurationPath 1 L | pathVisitsBall L R x 0 p}
  have hE : MeasurableSet E := (pathVisitsBall_isClosed L R x 0).measurableSet
  let s := splitTime t (tMax - t) ht (sub_pos.mpr hT)
  let P := configurationPrefix 1 L s
  have hPres : MeasurePreserving P (freePathLaw 1 L tMax) (freePathLaw 1 L t) := by
    have h := measurePreserving_configurationPrefix_freePathLaw 1 L ht (sub_pos.mpr hT)
    rw [show t + (tMax - t) = tMax by ring] at h
    exact h
  have hSub : P ⁻¹' E ⊆ E := by
    intro p hp
    obtain ⟨u, hu⟩ := hp
    exact ⟨prefixTime s u, hu⟩
  exact (hPres.measure_preimage hE.nullMeasurableSet).symm.le.trans (measure_mono hSub)

set_option maxHeartbeats 1800000 in
/-- The true two-half visitor failure probability decays as the seventh
inverse power of the mesh width, uniformly over compact warm temperatures. -/
theorem exists_canonicalLoopMeasure_real_warmTransportHalfVisitorFail_le
    {tMin tMax : ℝ} (hMin : 0 < tMin) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : Box) (v : Interaction) (T : Temperature)
      (_hN : 1 ≤ b.particles), b.density ≤ 2 → tMax ≤ b.side.val ^ 2 →
      tMin ≤ T.val⁻¹ / 2 → T.val⁻¹ / 2 ≤ tMax →
      0 < interactionPartitionFunction b v T →
      0 < interactionPartitionFunction (b.withParticles (b.particles - 1)) v T →
      interactionPartitionFunction (b.withParticles (b.particles - 1)) v T /
        interactionPartitionFunction b v T ≤ 2 →
      ∀ {r : ℝ}, 1 ≤ r → ∀ x : Torus b.side,
        (canonicalLoopMeasure b v T).real {p | WarmTransportHalfVisitorFail b T r ⌊r ^ 10⌋₊ x p} ≤ K / r ^ 7 := by
  obtain ⟨H, hH₀, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  obtain ⟨M, hM, hLocal⟩ := exists_freeSingletonPathLaw_localEvent_le_rpow tMax
  let C := H / (Real.sqrt tMin) ^ 3
  have hC : 0 ≤ C := div_nonneg hH₀ (by positivity)
  let K := 4 * (2 + C) * M.toReal * (201 : ℝ) ^ 3
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro b v T hN hD hSide hT₀ hT₁ hZ hBath hRatio r hr x
  let A := b.withParticles (b.particles - 1)
  let t := T.val⁻¹ / 2
  let E := {p : ConfigurationPath 1 b.side | pathVisitsBall b.side (200 * r) x 0 p}
  have ht : 0 < t := hMin.trans_le hT₀
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hE : MeasurableSet E := (pathVisitsBall_isClosed b.side (200 * r) x 0).measurableSet
  have hUpperHeat (y z : Torus b.side) : freeTorusHeatKernel b.side t y z ≤ ENNReal.ofReal C := by
    refine (hHeat b.side ht (hT₁.trans hSide) y z).trans (ENNReal.ofReal_le_ofReal ?_)
    have hBase : H / (Real.sqrt t) ^ 3 ≤ C :=
      div_le_div_of_nonneg_left hH₀ (by positivity)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hT₀) 3)
    exact (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans hBase
  have hFree : freePathLaw 1 b.side t E ≤ M * ENNReal.ofReal ((201 * r) ^ 3) := by
    refine (free_halfVisitor_le_atMax b.side ht hT₁ x).trans ?_
    have h := hLocal b.side x (show 0 ≤ 200 * r by positivity) hE (S := univ) MeasurableSet.univ
      (fun _ _ hVisit ↦ by
        obtain ⟨u, hu⟩ := hVisit
        refine ⟨mem_univ _, u, ?_⟩
        rwa [torusDistance_comm])
    simp only [measure_univ, ENNReal.one_rpow, mul_one] at h
    exact (h : freePathLaw 1 b.side tMax E ≤ _).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith only [hr]) 3)))
  let g := E.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hE
  have hFact := lintegral_canonicalHalfFactorialPathMeasure_one_le_removedLeg b v T hN hBath hg hUpperHeat
  dsimp only [g] at hFact
  rw [lintegral_indicator_const hE, one_mul, lintegral_indicator_const hE, one_mul] at hFact
  have hBathD : (A.particles : ℝ≥0∞) / (volume : Measure (Torus b.side)) univ ≤ 2 := by
    rw [volume_torus_univ]
    have hDp : ((A.particles : ℝ) / b.volume) ≤ 2 :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le b.particles 1)) b.volume_pos.le).trans hD
    change _ / ENNReal.ofReal b.volume ≤ _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos b.volume_pos, ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal hDp
  have hRat : ENNReal.ofReal (interactionPartitionFunction A v T) /
      ENNReal.ofReal (interactionPartitionFunction b v T) ≤ 2 := by
    rw [← ENNReal.ofReal_div_of_pos hZ, ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal hRatio
  have hCount : canonicalHalfFactorialPathMeasure b v T 1 E ≤
      (2 * (2 + ENNReal.ofReal C)) * (M * ENNReal.ofReal ((201 * r) ^ 3)) :=
    hFact.trans (mul_le_mul' (mul_le_mul' hRat (add_le_add hBathD le_rfl)) hFree)
  let cap := ((⌊r ^ 10⌋₊ + 1 : ℕ) : ℝ≥0∞)
  have hProb := canonicalLoopMeasure_warmTransportHalfVisitorFail_le b v T hZ r ⌊r ^ 10⌋₊ x
  have hDom := hProb.trans (ENNReal.div_le_div (mul_le_mul' le_rfl hCount) (le_rfl : cap ≤ cap))
  have hCap : 0 < ((⌊r ^ 10⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have hCap' : r ^ 10 ≤ ((⌊r ^ 10⌋₊ + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (r ^ 10)).le
  let cost := 2 * (2 * (2 + C) * (M.toReal * (201 * r) ^ 3))
  have hHdom : (2 : ℝ≥0∞) * ((2 * (2 + ENNReal.ofReal C)) * (M * ENNReal.ofReal ((201 * r) ^ 3))) / cap =
      ENNReal.ofReal (cost / ((⌊r ^ 10⌋₊ + 1 : ℕ) : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hCap, ENNReal.ofReal_natCast]
    congr 1
    dsimp only [cost]
    simp only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * (2 + C)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2) hC,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hM]
  change _ ≤ (2 : ℝ≥0∞) * ((2 * (2 + ENNReal.ofReal C)) * (M * ENNReal.ofReal ((201 * r) ^ 3))) / cap at hDom
  rw [hHdom, ENNReal.ofReal_le_ofReal_iff (div_nonneg (by dsimp only [cost]; positivity) hCap.le)] at hDom
  refine hDom.trans ((div_le_div_of_nonneg_left (by dsimp only [cost]; positivity) (pow_pos hr₀ _) hCap').trans_eq ?_)
  dsimp only [cost, K]
  field_simp [hr₀.ne']
  ring

end
end BoseEinstein
