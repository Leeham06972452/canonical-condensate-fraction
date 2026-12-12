import BoseEinstein.SparseProbeWarmBathPhaseAlignment
import OAI.Analysis.HardSphere.Bridges.BridgeHighMoment

/-! Short-time movement of the actual direct warm proposal away from
its initial anchor. -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

/-- A pinned replacement path exceeds a clearance radius during its
prefix of duration t times the normalized interval p. -/
def sparseProbeInitialProposalMove (L : SideLength) (t : ℝ) (u v : Point) (p : Time) (radius : ℝ) :
    Set Bridge.Noise :=
  {β | ∃ q : Time, radius < torusDistance L (localTorusPositionProject L u)
    (openArmPinnedSamplePath L t (u, v, β) (prefixTime p q) 0)}

private theorem sparseProbe_initialProposalDistance_le (L : SideLength) {t : ℝ}
    (u v : Point) (p : Time) (β : Bridge.Noise) (q : Time) {H : ℝ} (hH : 0 ≤ H)
    (hPins : ∀ j : Fin 3, |v j - u j| ≤ H * Real.sqrt (2 * t)) :
    torusDistance L (localTorusPositionProject L u)
      (openArmPinnedSamplePath L t (u, v, β) (prefixTime p q) 0) ≤
      3 * Real.sqrt (2 * t) * (H * (p : ℝ) + Bridge.prefixSize p β) := by
  let a := Real.sqrt (2 * t)
  let B := Bridge.leg t u v β (prefixTime p q) - u
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hPath : openArmPinnedSamplePath L t (u, v, β) (prefixTime p q) 0 =
      localTorusPositionProject L (u + B) := by
    rw [openArmPinnedSamplePath_apply]
    congr 1
    unfold B
    abel
  rw [hPath]
  have hPos : 0 ≤ a * (H * (p : ℝ) + Bridge.prefixSize p β) :=
    mul_nonneg ha (add_nonneg (mul_nonneg hH p.property.1) (Bridge.prefixSize_nonneg _ _))
  have hCoord (j : Fin 3) : dist (localTorusPositionProject L u j)
      (localTorusPositionProject L (u + B) j) ≤ a * (H * (p : ℝ) + Bridge.prefixSize p β) := by
    have hNorm : dist (localTorusPositionProject L u j) (localTorusPositionProject L (u + B) j) ≤ |B j| := by
      rw [localTorusPositionProject_add, Pi.add_apply, dist_comm, dist_eq_norm, add_sub_cancel_left]
      change ‖((B j : ℝ) : AddCircle L.val)‖ ≤ |B j|
      rw [← Real.norm_eq_abs]
      exact QuotientAddGroup.norm_mk_le_norm
    refine hNorm.trans ?_
    have hB : B j = ((p : ℝ) * (q : ℝ)) * (v j - u j) + a * ((prefixMap p) (β j)) q := by
      change (1 - ((p : ℝ) * (q : ℝ))) * u j + ((p : ℝ) * (q : ℝ)) * v j +
        a * β j (prefixTime p q) - u j = _
      rw [prefixMap_apply]
      ring
    rw [hB]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg p.property.1, abs_of_nonneg q.property.1, abs_of_nonneg ha]
    have hQ : (p : ℝ) * (q : ℝ) ≤ (p : ℝ) := mul_le_of_le_one_right p.property.1 q.property.2
    have hI : (p : ℝ) * (q : ℝ) * |v j - u j| ≤ a * (H * (p : ℝ)) := by
      exact (mul_le_mul hQ (hPins j) (abs_nonneg _) p.property.1).trans_eq (by ring)
    have hF : a * |((prefixMap p) (β j)) q| ≤ a * Bridge.prefixSize p β := by
      apply mul_le_mul_of_nonneg_left _ ha
      rw [← Real.norm_eq_abs]
      exact (((prefixMap p) (β j)).norm_coe_le_norm q).trans
        (Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖(prefixMap p) (β i)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))
    exact (add_le_add hI hF).trans_eq (by ring)
  exact (FreeVisits.torusDistance_le_three_of_coord L _ _ hPos hCoord).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
/-- The new bridge's initial escape probability tends to zero with the
physical anchor buffer, uniformly over box size and normalized pin
displacement. The cubic moment suffices for the ordered choices. -/
theorem exists_sparseProbeInitialProposalMove_le {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : SideLength) {t : ℝ}, 0 < t → ∀ (u v : Point),
      (∀ j : Fin 3, |v j - u j| ≤ H * Real.sqrt (2 * t)) →
      ∀ (p : Time) {radius : ℝ}, 0 < radius →
      Bridge.law (sparseProbeInitialProposalMove L t u v p radius) ≤
        ENNReal.ofReal (C * (Real.sqrt ((2 * t) * (p : ℝ)) / radius) ^ 3) := by
  let C := 27 * 8 * (H ^ 3 + 384 * normCubeMean)
  have hMean : 0 ≤ normCubeMean := normCubeMean_nonneg
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro L t ht u v hPins p radius hRadius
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
        have hp : (p : ℝ) ≤ Real.sqrt (p : ℝ) :=
          Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_left p.property.2 p.property.1])
        have hPow := pow_le_pow_left₀ (mul_nonneg hH p.property.1) (mul_le_mul_of_nonneg_left hp hH) 3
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
