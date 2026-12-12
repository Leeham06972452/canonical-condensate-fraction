import BoseEinstein.SparseProbeCrossArmBinMoment
import BoseEinstein.SparseProbePhysicalSameArmContact

/-! Uniform torus lifting for cross-arm bins with bounded relative chords. -/

namespace BoseEinstein

open Filter MeasureTheory Set OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped Topology ENNReal

open private μ₃ from BoseEinstein.SparseProbeCrossArmBinContact

noncomputable section

local notation "Noise₂" => ((Fin 3 → Noise) × (Fin 3 → Noise))

/-- A common torus pin has independent Euclidean lifts in the two
bridges. Subtracting each root lift removes this coordinate choice. -/
theorem sparseProbe_torusDistance_center_commonPin (L : SideLength) (u v c d : Point)
    (hPin : localTorusPositionProject L c = localTorusPositionProject L d) :
    torusDistance L (localTorusPositionProject L u) (localTorusPositionProject L v) =
      torusDistance L (localTorusPositionProject L ((u - c) - (v - d))) 0 := by
  have hDisp : localTorusPositionProject L ((u - c) - (v - d)) =
      localTorusPositionProject L u - localTorusPositionProject L v := by
    simp only [localTorusPositionProject_sub, hPin]
    abel
  unfold BoseEinstein.torusDistance
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [hDisp, Pi.sub_apply, Pi.zero_apply, dist_eq_norm, sub_zero]

private def sparseProbe_crossArmEnvelope (ω : Noise₂) : ℝ :=
  ∑ j : Fin 3, (‖bridge (ω.1 j)‖ + ‖bridge (ω.2 j)‖)

/-- The difference of the two normalized bridge fluctuations is bounded
uniformly in the times by one measurable path-size envelope. -/
private theorem norm_sparseProbeCrossArmFluctuation_le (ω : Noise₂) (p q : Time) :
    ‖fun j : Fin 3 ↦ bridge (ω.1 j) p - bridge (ω.2 j) q‖ ≤ sparseProbe_crossArmEnvelope ω := by
  have hE : 0 ≤ sparseProbe_crossArmEnvelope ω := by unfold sparseProbe_crossArmEnvelope; positivity
  apply (pi_norm_le_iff_of_nonneg hE).mpr
  intro j
  calc
    _ ≤ ‖bridge (ω.1 j)‖ + ‖bridge (ω.2 j)‖ := (norm_sub_le _ _).trans
      (add_le_add ((bridge (ω.1 j)).norm_coe_le_norm p) ((bridge (ω.2 j)).norm_coe_le_norm q))
    _ ≤ _ := Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖bridge (ω.1 i)‖ + ‖bridge (ω.2 i)‖)
      (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)

/-- Winding loss for two direct arms centered at their common root. -/
theorem sparseProbe_crossArmBinTorusHit_le (L : SideLength) (s v t w : Time) (hsv : s ≤ v) (htw : t ≤ w)
    (phase : Time → Time) (shift : Point) (drift : Time → Point) {H a r : ℝ}
    (hChord : ∀ q, ‖shift + drift q‖ ≤ H) (ha : 0 < a) :
    let Z (ω : Noise₂) (q : Time) :=
      shift + drift q + (fun j ↦ bridge (ω.1 j) (sparseProbeBridgeBinTime s v hsv q) -
        bridge (ω.2 j) (sparseProbeBridgeBinTime t w htw (phase q)))
    (μ₃.prod μ₃) {ω | ∃ q : Time, torusDistance L (localTorusPositionProject L (a • Z ω q)) 0 ≤ a * r} ≤
      (μ₃.prod μ₃) (sparseProbeCrossArmBinHit s v t w hsv htw phase shift drift r) +
        (μ₃.prod μ₃) {ω | L.val / 2 < a * (H + sparseProbe_crossArmEnvelope ω)} := by
  intro Z
  let B := {ω : Noise₂ | L.val / 2 < a * (H + sparseProbe_crossArmEnvelope ω)}
  refine (measure_mono (t := sparseProbeCrossArmBinHit s v t w hsv htw phase shift drift r ∪ B) ?_).trans
    (measure_union_le _ _)
  rintro ω ⟨q, hq⟩
  by_cases hB : ω ∈ B
  · exact Or.inr hB
  · left
    refine ⟨q, ?_⟩
    have hNorm : ‖Z ω q‖ ≤ H + sparseProbe_crossArmEnvelope ω :=
      (norm_add_le _ _).trans (add_le_add (hChord q) (norm_sparseProbeCrossArmFluctuation_le ω _ _))
    have hScaled : ‖a • Z ω q‖ ≤ L.val / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left hNorm ha.le).trans (le_of_not_gt hB)
    have hLift := sparseProbe_liftedNorm_le_torusDistance L (a • Z ω q) 0
      (by simpa only [sub_zero] using hScaled)
    have hZero : localTorusPositionProject L 0 = 0 := by
      ext j
      exact AddCircle.coe_zero L.val
    rw [sub_zero, hZero, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hLift
    exact le_of_mul_le_mul_left (hLift.trans hq) ha

/-- The winding-loss upper bound tends to zero for fixed arm scale and
fixed bound on the relative deterministic chords. -/
theorem sparseProbe_tendsto_crossArmBinTorusTail (H a : ℝ) :
    Tendsto (fun L : ℝ ↦ (μ₃.prod μ₃)
      {ω | L / 2 < a * (H + sparseProbe_crossArmEnvelope ω)}) atTop (𝓝 0) := by
  have hE : Measurable sparseProbe_crossArmEnvelope := by
    unfold sparseProbe_crossArmEnvelope
    exact Finset.measurable_sum _ fun j _ ↦
      ((measurable_bridge.comp ((measurable_pi_apply j).comp measurable_fst)).norm).add
        ((measurable_bridge.comp ((measurable_pi_apply j).comp measurable_snd)).norm)
  have hM : Measurable (fun ω : Noise₂ ↦ a * (H + sparseProbe_crossArmEnvelope ω)) :=
    (hE.const_add H).const_mul a
  exact (sparseProbe_tendsto_oversize _ hM).comp (tendsto_atTop_atTop.mpr fun b ↦
    ⟨2 * b, fun x hx ↦ (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr (by linarith only [hx])⟩)

end
end BoseEinstein
