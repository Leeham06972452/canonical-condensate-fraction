import BoseEinstein.SparseProbeWarmInitialProposalTail

/-! The initial escape constant depends on the drift inside the prefix. -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseProbe_initialProposalDistance_le from BoseEinstein.SparseProbeWarmInitialProposalTail

noncomputable section

set_option maxHeartbeats 1200000 in
/-- A uniform initial escape bound when the normalized drift inside the
prefix is bounded, independently of normalized separation of the pins. -/
theorem exists_sparseProbeInitialProposalMove_le_of_prefixDrift :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : SideLength) {t : ℝ}, 0 < t → ∀ (u v : Point) {H : ℝ}, 0 ≤ H →
      (∀ j : Fin 3, |v j - u j| ≤ H * Real.sqrt (2 * t)) →
      ∀ (p : Time), H * Real.sqrt (p : ℝ) ≤ 1 → ∀ {radius : ℝ}, 0 < radius →
      Bridge.law (sparseProbeInitialProposalMove L t u v p radius) ≤
        ENNReal.ofReal (C * (Real.sqrt ((2 * t) * (p : ℝ)) / radius) ^ 3) := by
  let C := 27 * 8 * (1 + 384 * normCubeMean)
  have hMean : 0 ≤ normCubeMean := normCubeMean_nonneg
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro L t ht u v H hH hPins p hDrift radius hRadius
  let a := Real.sqrt (2 * t)
  let R (β : Bridge.Noise) := (3 * a) * (H * (p : ℝ) + Bridge.prefixSize p β)
  let G (β : Bridge.Noise) := ENNReal.ofReal (R β ^ 3)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hG : Measurable G := ((Bridge.prefixSize_continuous p).measurable.const_add _ |>.const_mul _ |>.pow_const 3).ennreal_ofReal
  have hSub : sparseProbeInitialProposalMove L t u v p radius ⊆ {β | ENNReal.ofReal (radius ^ 3) ≤ G β} := by
    rintro β ⟨q, hq⟩
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hRadius.le ?_ _)
    exact (le_of_lt hq).trans (sparseProbe_initialProposalDistance_le L u v p β q hH hPins)
  have hp₀ : 0 ≤ (p : ℝ) := p.property.1
  have hP (β : Bridge.Noise) : 0 ≤ Bridge.prefixSize p β := Bridge.prefixSize_nonneg p β
  let T (β : Bridge.Noise) := ENNReal.ofReal (Bridge.prefixSize p β ^ 3)
  have hT : Measurable T := ((Bridge.prefixSize_continuous p).measurable.pow_const 3).ennreal_ofReal
  have hPrefix : (∫⁻ β, T β ∂Bridge.law) ≤ ENNReal.ofReal (384 * (Real.sqrt (p : ℝ)) ^ 3 * normCubeMean) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (Bridge.prefixSize_cube_integrable p)
      (ae_of_all _ fun β ↦ pow_nonneg (hP β) _)]
    exact ENNReal.ofReal_le_ofReal (Bridge.prefixSize_cube_mean p)
  have hInt : (∫⁻ β, G β ∂Bridge.law) ≤ ENNReal.ofReal (C * (Real.sqrt ((2 * t) * (p : ℝ))) ^ 3) := by
    calc
      _ ≤ ∫⁻ β, ENNReal.ofReal ((3 * a) ^ 3 * 8) *
          (ENNReal.ofReal ((H * (p : ℝ)) ^ 3) + T β) ∂Bridge.law := by
        apply lintegral_mono
        intro β
        change ENNReal.ofReal (R β ^ 3) ≤ ENNReal.ofReal ((3 * a) ^ 3 * 8) *
          (ENNReal.ofReal ((H * (p : ℝ)) ^ 3) + ENNReal.ofReal (Bridge.prefixSize p β ^ 3))
        unfold R
        rw [← ENNReal.ofReal_add (by positivity) (pow_nonneg (hP β) _),
          ← ENNReal.ofReal_mul (by positivity), mul_pow]
        apply ENNReal.ofReal_le_ofReal
        have h := loose_add_pow (mul_nonneg hH p.property.1) (hP β) 3
        norm_num only [Nat.reducePow, Nat.cast_ofNat] at h
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h (by positivity)
      _ = ENNReal.ofReal ((3 * a) ^ 3 * 8) * (ENNReal.ofReal ((H * (p : ℝ)) ^ 3) +
          ∫⁻ β, T β ∂Bridge.law) := by
        let S (β : Bridge.Noise) := ENNReal.ofReal ((H * (p : ℝ)) ^ 3) + T β
        have hS : Measurable S := measurable_const.add hT
        change (∫⁻ β, ENNReal.ofReal ((3 * a) ^ 3 * 8) * S β ∂Bridge.law) = _
        rw [lintegral_const_mul _ hS]
        change ENNReal.ofReal ((3 * a) ^ 3 * 8) * (∫⁻ β, S β ∂Bridge.law) = _
        have hAdd : (∫⁻ β, S β ∂Bridge.law) =
            ENNReal.ofReal ((H * (p : ℝ)) ^ 3) + ∫⁻ β, T β ∂Bridge.law := by
          let U (_ : Bridge.Noise) := ENNReal.ofReal ((H * (p : ℝ)) ^ 3)
          have hU : Measurable U := measurable_const
          change (∫⁻ β, U β + T β ∂Bridge.law) = _
          rw [lintegral_add_left hU]
          unfold U
          rw [lintegral_const, measure_univ, mul_one]
        rw [hAdd]
      _ ≤ _ := by
        refine (mul_le_mul' le_rfl (add_le_add le_rfl hPrefix)).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hHp : H * (p : ℝ) ≤ Real.sqrt (p : ℝ) := by
          calc
            _ = (H * Real.sqrt (p : ℝ)) * Real.sqrt (p : ℝ) := by
              rw [mul_assoc, ← pow_two, Real.sq_sqrt p.property.1]
            _ ≤ 1 * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_right hDrift (Real.sqrt_nonneg _)
            _ = _ := one_mul _
        have hPow := pow_le_pow_left₀ (mul_nonneg hH p.property.1) hHp 3
        refine (mul_le_mul_of_nonneg_left (add_le_add hPow le_rfl) (by positivity)).trans_eq ?_
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * t)]
        unfold C a
        ring
  have hε : ENNReal.ofReal (radius ^ 3) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hRadius _)).ne'
  refine ((measure_mono hSub).trans (meas_ge_le_lintegral_div hG.aemeasurable hε ENNReal.ofReal_ne_top)).trans ?_
  refine (ENNReal.div_le_div_right hInt _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (pow_pos hRadius 3)]
  congr 1
  ring

end
end BoseEinstein
