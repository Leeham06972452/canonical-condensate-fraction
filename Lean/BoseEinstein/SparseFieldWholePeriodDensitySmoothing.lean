import BoseEinstein.SparseFieldWholePeriodSectorSmoothing

/-! Pointwise smoothing of the actual max-normalized sector density. -/
namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

private theorem measurable_wholePeriodCutDensity (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) :
    Measurable (canonicalStaticFieldCutOneBodyDensity b v T w (-1)) :=
  Finset.measurable_fun_sum _ fun j _ ↦
    ((measurable_canonicalStaticFieldCutConfigurationDensity b v T hw (-1)).comp
      (splitRootConfiguration b j).symm.measurable).lintegral_prod_right'

set_option maxHeartbeats 1000000 in
/-- The almost-everywhere form of many-period smoothing for actual signed-field Gibbs sectors.
The terminal bath is the sector obtained by removing exactly two marked arms. -/
theorem ae_wholePeriod_sectorSmoothing (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T)
    (j : Fin (b.particles + 1)) (k : ℕ) (hk : 0 < k)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (μ : ℝ) (c : ℝ≥0∞)
    (hHeat : ∀ {s : ℝ}, 0 < s → s ≤ (2 * k : ℕ) * T.val⁻¹ → ∀ x y,
      wholePeriodOneParticleFieldKernel b.side s w (x, y) ≤ c * freeTorusHeatKernel b.side s x y) :
    let P := 2 * k
    let l := (k : ℝ) * T.val⁻¹
    let q (m : Fin (b.particles + 1)) := ENNReal.ofReal (staticFieldSectorWeight b v T w (-1) μ m)
    let n (m : ℕ) := canonicalStaticFieldCutOneBodyDensity (b.withParticles m) v T w (-1)
    let m : Fin (b.particles + 1) := ⟨j.val - P, (Nat.sub_le _ _).trans_lt j.isLt⟩
    ∀ᵐ x : Torus b.side ∂volume, q j * n j x ≤
      c * c * wholePeriodShortReturnCost b.side T μ P +
      if P < j.val then
        (ENNReal.ofReal (Real.exp (μ * (P : ℝ) / T.val)) * q m) *
          (c * c * ∫⁻ y, freeTorusHeatKernel b.side l x y * n m y)
      else 0 := by
  intro P l q n m
  let S := c * c * wholePeriodShortReturnCost b.side T μ P
  let R := ENNReal.ofReal (Real.exp (μ * (P : ℝ) / T.val)) * q m
  let G (x : Torus b.side) := c * c * ∫⁻ y, freeTorusHeatKernel b.side l x y * n m y
  let A (x : Torus b.side) := q j * n j x
  let B (x : Torus b.side) := S + if P < j.val then R * G x else 0
  have hA : Measurable A := (measurable_wholePeriodCutDensity (b.withParticles j) v T hw).const_mul (q j)
  have hH : Measurable (fun p : Torus b.side × Torus b.side ↦ freeTorusHeatKernel b.side l p.1 p.2) :=
    measurable_freeTorusHeatKernel b.side l
  have hN : Measurable (fun p : Torus b.side × Torus b.side ↦ n m p.2) :=
    (measurable_wholePeriodCutDensity (b.withParticles m) v T hw).comp measurable_snd
  have hG : Measurable G := (hH.mul hN).lintegral_prod_right'.const_mul (c * c)
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hA (g := B) fun U hU _ ↦ ?_
  let f := U.indicator (fun _ : Torus b.side ↦ (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hU
  have h := lintegral_wholePeriod_sectorSmoothing b v T hZ j k hk hw hC μ c hHeat hf
  change (∫⁻ x, f x * A x) ≤ S * (∫⁻ x, f x) +
    if P < j.val then R * (∫⁻ x, f x * G x) else 0 at h
  have hLeft : (∫⁻ x, f x * S) = S * ∫⁻ x, f x := by
    simp only [mul_comm _ S, lintegral_const_mul S hf]
  have hRight : (∫⁻ x, f x * (if P < j.val then R * G x else 0)) =
      if P < j.val then R * (∫⁻ x, f x * G x) else 0 := by
    by_cases hp : P < j.val
    · simp only [ite_eq_left hp, mul_left_comm (f _) R]
      exact lintegral_const_mul R (hf.mul hG)
    · simp [hp]
  have hSum : (∫⁻ x, f x * B x) = S * (∫⁻ x, f x) +
      if P < j.val then R * (∫⁻ x, f x * G x) else 0 := by
    dsimp only [B]
    simp only [mul_add, lintegral_add_left (hf.mul_const S), hLeft, hRight]
  have hInd (H : Torus b.side → ℝ≥0∞) : (fun x ↦ f x * H x) = U.indicator H := by
    funext x
    by_cases hx : x ∈ U <;> simp [f, hx]
  rw [← hSum, hInd, hInd, lintegral_indicator hU, lintegral_indicator hU] at h
  exact h

end
end BoseEinstein
