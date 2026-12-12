import BoseEinstein.SparseFieldBoundedColdSectorSmoothing
import BoseEinstein.SparseFieldWholePeriodSmoothing
import BoseEinstein.SparseFieldSmoothingClocks
import BoseEinstein.SparseFieldSmoothingGaussian

/-! Uniform cold Gaussian control of bounded-repulsion attractive sectors. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem continuous_sparseTorusEnvelopeReal_cold {ι : Type*} [Fintype ι]
    (L : SideLength) (r : ℝ) (z : ι → Torus L) :
    Continuous (sparseTorusEnvelopeReal L r z) := by
  unfold sparseTorusEnvelopeReal
  apply continuous_finsetSum _
  intro i _
  simp_rw [torusDistance_comm L (z i)]
  exact Real.continuous_exp.comp ((continuous_torusDistance_right L (z i)).neg.div_const r)

set_option maxHeartbeats 2300000 in
/-- A uniform Kato factor, a dyadic clock at the healing time, and the
bounded chemical-potential charge give fixed smoothing constants. -/
theorem exists_boundedColdGaussianSmoothing_of_sparseEnvelope
    {D : ℝ≥0∞} (hD : D ≠ ∞) {ν M : ℝ} (hν : ν < 1) :
    ∃ gain > (0 : ℝ), ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧
      ∀ (b : Box) (v : BoundedRepulsion) (T : Temperature) {r K ε : ℝ},
        1 ≤ K → K ^ 2 ≤ T.val⁻¹ → 4 * K < b.side.val → 0 < r → r ≤ K →
        0 ≤ ε → ε ≤ gain → ∀ μ : ℝ, 0 ≤ μ → μ * K ^ 2 ≤ M →
        ∀ {ι : Type*} [Fintype ι] (z : ι → Torus b.side), SparseTorusGrowth b.side z r K D ν →
        let f (x : Torus b.side) := (ε / r ^ 2) * sparseTorusEnvelopeReal b.side r z x
        let q := staticFieldSectorWeight b (.bounded v) T f 1 μ
        let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) :=
          ENNReal.ofReal (q j) * canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.bounded v) T f 1 x
        ∃ t : ℝ, K ^ 2 / 4 ≤ t ∧ t ≤ K ^ 2 ∧
          ∀ j : Fin (b.particles + 1), ∃ bath : Fin 2 → Fin (b.particles + 1), ∀ᵐ x ∂volume,
            ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
              ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel b.side t x y * ρ (bath k) y := by
  obtain ⟨A, hA, hKato⟩ := exists_uniform_wholePeriodOneParticleFieldKernel_sparseEnvelope_le hD hν
  obtain ⟨H, hH, hGaussian⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let gain := (1 / 2 : ℝ) / (1 + A.toReal)
  let G := 4 * Real.exp (2 * M)
  let B := G * (8 * H)
  have hGain : 0 < gain := div_pos (by norm_num) (by positivity)
  have hG₀ : 0 ≤ G := by dsimp only [G]; positivity
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨gain, hGain, B, G, hB₀, hG₀, ?_⟩
  intro b v T r K ε hK hLong hSide hr hrK hε hεGain μ hμ hμK ι _ z hGrowth f q ρ
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨p, hLo, hHi, _⟩ := exists_sparseFieldDyadicClock T hK₀ hLong
  let s := coldDyadicWindow T p
  let t := s / 2
  have hs : 0 < s := coldDyadicWindow_pos T p
  have ht : 0 < t := half_pos hs
  have hsLo : 1 / 2 ≤ s := by
    have hKsq : 1 ≤ K ^ 2 := one_le_pow₀ hK
    change K ^ 2 / 4 ≤ s / 2 at hLo
    linarith only [hKsq, hLo]
  have hsHi : s ≤ 2 * K ^ 2 := by
    change s / 2 ≤ K ^ 2 at hHi
    linarith only [hHi]
  have hL : 1 ≤ b.side.val := by linarith only [hSide, hK]
  have hsSide : s ≤ b.side.val ^ 2 := by
    have hSquare := pow_le_pow_left₀ (show 0 ≤ 4 * K by positivity) hSide.le 2
    nlinarith only [hsHi, hSquare, sq_nonneg K]
  have hSqrt : 1 / 2 ≤ Real.sqrt s := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hsLo])
  have hReturn : freeTorusHeatKernel b.side s 0 0 ≤ ENNReal.ofReal (8 * H) := by
    have h := hGaussian b.side hs hsSide 0 0
    have hZero : torusDistance b.side 0 0 = 0 := by simp [torusDistance]
    rw [hZero, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (pow_pos (Real.sqrt_pos.mpr hs) 3)]
    have hP : (1 / 2 : ℝ) ^ 3 ≤ (Real.sqrt s) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hSqrt _
    nlinarith only [mul_le_mul_of_nonneg_left hP hH]
  have hCharge : ENNReal.ofReal (Real.exp (μ * s)) ≤ ENNReal.ofReal (Real.exp (2 * M)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hsHi hμ
    linarith only [h, hμK]
  have hf : Continuous f := (continuous_sparseTorusEnvelopeReal_cold b.side r z).const_mul _
  have hf₀ (x : Torus b.side) : 0 ≤ f x := by
    unfold f sparseTorusEnvelopeReal
    exact mul_nonneg (div_nonneg hε (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
  have hfC (x : Torus b.side) : f x ≤ (ε / r ^ 2) * (Fintype.card ι : ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hε (sq_nonneg _))
    unfold sparseTorusEnvelopeReal
    calc
      _ ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hr.le)
      _ = _ := by simp
  have hDom (x : Torus b.side) : ENNReal.ofReal |(-f x)| =
      ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope b.side r z x := by
    rw [abs_neg, abs_of_nonneg (hf₀ x), sparseTorusEnvelope_eq_ofReal,
      ← ENNReal.ofReal_mul (div_nonneg hε (sq_nonneg _))]
  have hGainHalf : gain * A.toReal ≤ 1 / 2 := by
    dsimp only [gain]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + A.toReal)]
    linarith
  have hHalf : ε * A.toReal ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hεGain ENNReal.toReal_nonneg).trans hGainHalf
  have hFactor : (1 - ENNReal.ofReal ε * A)⁻¹ ≤ (2 : ℝ≥0∞) := by
    rw [← inv_inv (2 : ℝ≥0∞)]
    apply ENNReal.inv_le_inv.mpr
    have hInv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hInv, ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (mul_nonneg hε ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hHalf])
  have hHeat (x y : Torus b.side) : wholePeriodOneParticleFieldKernel b.side t (fun x ↦ -f x) (x, y) ≤
      (2 : ℝ≥0∞) * freeTorusHeatKernel b.side t x y :=
    (hKato b.side z hr hrK hSide ht (hHi.trans (by nlinarith only [sq_nonneg K])) hε hGrowth
      (fun x ↦ -f x) hf.measurable.neg (fun x ↦ (hDom x).le) x y).trans (mul_le_mul' hFactor le_rfl)
  have hG : (2 : ℝ≥0∞) * 2 * ENNReal.ofReal (Real.exp (μ * s)) ≤ ENNReal.ofReal G := by
    refine (mul_le_mul' le_rfl hCharge).trans_eq ?_
    dsimp only [G]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hB : (2 : ℝ≥0∞) * 2 * ENNReal.ofReal (Real.exp (μ * s)) *
      freeTorusHeatKernel b.side s 0 0 ≤ ENNReal.ofReal B := by
    exact (mul_le_mul' hG hReturn).trans_eq (ENNReal.ofReal_mul hG₀).symm
  refine ⟨t, hLo, hHi, ?_⟩
  exact boundedColdGaussianSmoothing_allSectors b v T p hL hf.measurable
    (Eventually.of_forall fun _ ↦ hf.continuousAt) hf₀ hfC μ 2 (by norm_num) hHeat hB hG

end
end BoseEinstein
