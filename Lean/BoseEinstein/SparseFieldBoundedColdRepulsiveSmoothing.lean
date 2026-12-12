import BoseEinstein.SparseFieldBoundedColdSectorSmoothing
import BoseEinstein.SparseFieldComplementSectorWeights

/-! Repulsive cold Gaussian smoothing with exact constant-field cancellation. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem bridgeEndpointKernel_const_eq_scale (B : Box) (t : ℝ)
    (a : ℝ≥0∞) (p : LabelledEndpoints B) :
    bridgeEndpointKernel B t (fun _ ↦ a) p = a * bridgeEndpointKernel B t (fun _ ↦ 1) p := by
  unfold bridgeEndpointKernel
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [bridgeWeightAverage, lintegral_const, measure_univ, mul_one]
  ac_rfl

/-- A bounded nonnegative attractive potential contributes at most its
constant maximum on a single free bridge. -/
private theorem attractive_oneParticleFieldKernel_le_constant
    (L : SideLength) {t : ℝ} (ht : 0 < t)
    {f : Torus L → ℝ} (hf : Measurable f) {C : ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (x y : Torus L) :
    wholePeriodOneParticleFieldKernel L t (fun z ↦ -f z) (x, y) ≤
      ENNReal.ofReal (Real.exp (C * t)) * freeTorusHeatKernel L t x y := by
  rw [wholePeriodOneParticleFieldKernel_eq_action]
  let p : LabelledEndpoints ⟨1, L⟩ := (fun _ ↦ x, fun _ ↦ y)
  let a := ENNReal.ofReal (Real.exp (C * t))
  have hWeight (ω : ConfigurationPath 1 L) : ENNReal.ofReal (Real.exp (-(t * ∫ u : Time, -f (ω u 0)))) ≤ a := by
    have hMeas : Measurable (fun u : Time ↦ f (ω u 0)) :=
      hf.comp ((measurable_pi_apply 0).comp ω.continuous.measurable)
    have hInt : Integrable (fun u : Time ↦ f (ω u 0)) := Integrable.of_bound hMeas.aestronglyMeasurable
      C (Eventually.of_forall fun u ↦ by rw [Real.norm_of_nonneg (hf₀ _)]; exact hfC _)
    have hAvg : (∫ u : Time, f (ω u 0)) ≤ C := by
      have h := integral_mono hInt (integrable_const C) (fun u ↦ hfC (ω u 0))
      rwa [integral_const, probReal_univ, one_smul] at h
    rw [integral_neg, mul_neg, neg_neg]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left hAvg ht.le).trans_eq (mul_comm _ _)))
  have h := bridgeEndpointKernel_mono_weight ⟨1, L⟩ t p hWeight
  rw [bridgeEndpointKernel_const_eq_scale, bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one] at h
  exact h

set_option maxHeartbeats 2600000 in
/-- A bounded nonnegative physical potential has the same cold smoothing
constant as zero field. The complementary attractive kernel and the
shifted chemical potential contribute reciprocal constant factors. -/
theorem boundedColdRepulsiveGaussianSmoothing_allSectors
    (b : Box) (v : BoundedRepulsion) (T : Temperature) (p : ℕ) (hL : 1 ≤ b.side.val)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hwc : ∀ᵐ x ∂volume, ContinuousAt w x)
    {C : ℝ} (hw₀ : ∀ x, 0 ≤ w x) (hwC : ∀ x, w x ≤ C) (μ : ℝ)
    {B G : ℝ}
    (hB : ENNReal.ofReal (Real.exp (μ * coldDyadicWindow T p)) *
      freeTorusHeatKernel b.side (coldDyadicWindow T p) 0 0 ≤ ENNReal.ofReal B)
    (hG : ENNReal.ofReal (Real.exp (μ * coldDyadicWindow T p)) ≤ ENNReal.ofReal G) :
    let q := staticFieldSectorWeight b (.bounded v) T w (-1) μ
    let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) :=
      ENNReal.ofReal (q j) * canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.bounded v) T w (-1) x
    ∀ j : Fin (b.particles + 1), ∃ bath : Fin 2 → Fin (b.particles + 1), ∀ᵐ x ∂volume,
      ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
        ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel b.side (coldDyadicWindow T p / 2) x y * ρ (bath k) y := by
  intro q ρ j
  let s := coldDyadicWindow T p
  let l := s / 2
  let a := Interaction.bounded v
  let f (x : Torus b.side) := C - w x
  let c := ENNReal.ofReal (Real.exp (C * l))
  have hf : Measurable f := measurable_const.sub hw
  have hfc : ∀ᵐ x ∂volume, ContinuousAt f x := hwc.mono fun _ hx ↦ continuousAt_const.sub hx
  have hf₀ (x : Torus b.side) : 0 ≤ f x := sub_nonneg.mpr (hwC x)
  have hfC (x : Torus b.side) : f x ≤ C := sub_le_self C (hw₀ x)
  have ht : 0 < l := half_pos (coldDyadicWindow_pos T p)
  have hHeat (x y : Torus b.side) : wholePeriodOneParticleFieldKernel b.side l (fun z ↦ -f z) (x, y) ≤
      c * freeTorusHeatKernel b.side l x y :=
    attractive_oneParticleFieldKernel_le_constant b.side ht hf hf₀ hfC x y
  have hScale : (c * c) * ENNReal.ofReal (Real.exp ((μ - C) * s)) =
      ENNReal.ofReal (Real.exp (μ * s)) := by
    unfold c
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    dsimp only [l]
    ring
  have hB' : (c * c) * ENNReal.ofReal (Real.exp ((μ - C) * s)) *
      freeTorusHeatKernel b.side s 0 0 ≤ ENNReal.ofReal B := by
    rw [hScale]
    exact hB
  have hG' : (c * c) * ENNReal.ofReal (Real.exp ((μ - C) * s)) ≤ ENNReal.ofReal G := by
    rw [hScale]
    exact hG
  obtain ⟨bath, hBath⟩ := boundedColdGaussianSmoothing_allSectors b v T p hL hf hfc hf₀ hfC
    (μ - C) c ENNReal.ofReal_ne_top hHeat hB' hG' j
  let Q := staticFieldSectorWeight b a T f 1 (μ - C)
  let d (i : Fin (b.particles + 1)) := canonicalStaticFieldCutOneBodyDensity (b.withParticles i) a T f 1
  let R (i : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (Q i) * d i x
  have hwEq : (fun x ↦ C - f x) = w := funext fun x ↦ by dsimp only [f]; ring
  have he (i : Fin (b.particles + 1)) : R i =ᵐ[volume] ρ i := by
    have hQ : Q i = q i := by
      have h := staticFieldSectorWeight_complement_shift b a T hf hf₀ hfC μ i
      rw [hwEq] at h
      exact h
    have hD := ae_canonicalStaticFieldCutOneBodyDensity_complement (b.withParticles i) a T
      (boundedPartitionFunction_pos (b.withParticles i) v T) hf hf₀ hfC
    rw [hwEq] at hD
    filter_upwards [hD] with x hX
    change ENNReal.ofReal (Q i) * d i x = ENNReal.ofReal (q i) *
      canonicalStaticFieldCutOneBodyDensity (b.withParticles i) a T w (-1) x
    rw [hQ, hX]
  refine ⟨bath, ?_⟩
  filter_upwards [hBath, he j] with x hx hj
  change R j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
    ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel b.side l x y * R (bath k) y at hx
  rw [hj] at hx
  refine hx.trans_eq (congrArg (fun z ↦ ENNReal.ofReal B + ENNReal.ofReal G * z) ?_)
  exact Finset.sum_congr rfl (fun k _ ↦ lintegral_congr_ae
    ((he (bath k)).mono (fun y hy ↦ congrArg (freeTorusHeatKernel b.side l x y * ·) hy)))

end
end BoseEinstein
