import BoseEinstein.SparseFieldBoundedColdHeatPacket
import BoseEinstein.SparseFieldColdSectorWeights

/-! The max-weighted cold Gaussian smoothing inequality for bounded repulsion. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal
open private measurable_freeTorusHeatKernel_column from BoseEinstein.SparseFieldColdRawSingletonProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2800000 in
/-- The bounded-repulsion pressure sector depends on its own and its
preceding sector's smoothed densities at the actual dyadic cut. -/
theorem ae_boundedColdStaticFieldSectorWeight_mul_density_le_gaussian
    (b : Box) (v : BoundedRepulsion) (T : Temperature) (p : ℕ) (hL : 1 ≤ b.side.val)
    {m : ℕ} (hm : m + 1 ≤ b.particles)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (μ : ℝ)
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hHeat : ∀ x y, wholePeriodOneParticleFieldKernel b.side (coldDyadicWindow T p / 2)
      (fun z ↦ -f z) (x, y) ≤ c * freeTorusHeatKernel b.side (coldDyadicWindow T p / 2) x y) :
    let i : Fin (b.particles + 1) := ⟨m, by omega⟩
    let j : Fin (b.particles + 1) := ⟨m + 1, by omega⟩
    let q := staticFieldSectorWeight b (.bounded v) T f 1 μ
    let s := coldDyadicWindow T p
    let l := s / 2
    let n (k : Fin (b.particles + 1)) (x : Torus b.side) :=
      ENNReal.ofReal (q k) * canonicalStaticFieldCutOneBodyDensity (b.withParticles k) (.bounded v) T f 1 x
    ∀ᵐ x : Torus b.side ∂volume, n j x ≤
      (c * c) * ENNReal.ofReal (Real.exp (μ * s)) *
        (freeTorusHeatKernel b.side s x x +
          (∫⁻ y, freeTorusHeatKernel b.side l x y * n j y) +
            ∫⁻ y, freeTorusHeatKernel b.side l x y * n i y) := by
  intro i j q s l n
  let a := Interaction.bounded v
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let r := s / T.val⁻¹
  let χ := Real.exp (-μ / T.val)
  let ZA := canonicalStaticFieldLoopMeasure A a T f 1 univ
  let ZB := canonicalStaticFieldLoopMeasure B a T f 1 univ
  let dA := canonicalStaticFieldCutOneBodyDensity A a T f 1
  let dB := canonicalStaticFieldCutOneBodyDensity B a T f 1
  have hZ := boundedPartitionFunction_pos b v T
  have hZ₀ := boundedPartitionFunction_pos A v T
  have hZ₁ := boundedPartitionFunction_pos B v T
  have hab (x : Torus b.side) : |f x| ≤ C := (abs_of_nonneg (hf₀ x)).trans_le (hfC x)
  have hqi := (staticFieldSectorWeight_pos_le_one b a T hf hab 1 μ i hZ hZ₀).2
  have hqA : ENNReal.ofReal (q i) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hqi
  have hRatio : ENNReal.ofReal (q j) * (ENNReal.ofReal χ * (ZB⁻¹ * ZA)) = ENNReal.ofReal (q i) :=
    staticFieldSectorWeight_mul_shifted_attractiveBathRatio b a T hZ hm hZ₀ hZ₁ hf hf₀ hfC μ
  have hχ : 0 < χ := Real.exp_pos _
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hr : 0 ≤ r := div_nonneg (coldDyadicWindow_pos T p).le hβ.le
  have hr₁ : r ≤ 1 := (div_le_one₀ hβ).mpr (coldDyadicWindow_lt_period T p).le
  have hOne (r : ℝ) (hr : r ≤ 1) : ENNReal.ofReal r ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr
  have hExp : ENNReal.ofReal (Real.exp (μ * s)) * ENNReal.ofReal (χ ^ r) = 1 := by
    rw [exp_fugacity_rpow_timeFraction T μ s, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have hSum : μ * s + -μ * s = 0 := by ring
    rw [hSum, Real.exp_zero, ENNReal.ofReal_one]
  let g := freeTorusHeatKernel b.side l
  have hDA : Measurable dA := Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_canonicalStaticFieldCutConfigurationDensity A a T hf 1).comp
      (splitRootConfiguration A i).symm.measurable).lintegral_prod_right'
  have hDB : Measurable dB := Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_canonicalStaticFieldCutConfigurationDensity B a T hf 1).comp
      (splitRootConfiguration B i).symm.measurable).lintegral_prod_right'
  filter_upwards [ae_boundedColdAttractiveCutOneBodyDensity_le_shifted_gaussian
    b m v T p hL hf hfc hf₀ hfC c hc hHeat hχ] with x hx
  let G := freeTorusHeatKernel b.side s x x
  let J := ∫⁻ y, g x y * dB y
  let I := ∫⁻ y, g x y * dA y
  have hGx : Measurable (g x) := measurable_freeTorusHeatKernel_column b.side l x
  change ENNReal.ofReal (χ ^ r) * dB x ≤
    (c * c) * (ENNReal.ofReal (1 - r) * J +
      ENNReal.ofReal r * (ENNReal.ofReal χ * ((ZB⁻¹ * ZA) * (G + I)))) at hx
  have hMult := mul_le_mul' (a := ENNReal.ofReal (q j)) le_rfl hx
  have hRearrange :
      ENNReal.ofReal (q j) * ((c * c) * (ENNReal.ofReal (1 - r) * J +
        ENNReal.ofReal r * (ENNReal.ofReal χ * ((ZB⁻¹ * ZA) * (G + I))))) =
      (c * c) * (ENNReal.ofReal (1 - r) * (ENNReal.ofReal (q j) * J) +
        ENNReal.ofReal r * (ENNReal.ofReal (q i) * (G + I))) := by
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (q j)) (c * c), mul_assoc, mul_add]
    apply congrArg ((c * c) * ·)
    apply congrArg₂ (· + ·)
    · ac_rfl
    · rw [show ENNReal.ofReal (q j) * (ENNReal.ofReal r *
          (ENNReal.ofReal χ * ((ZB⁻¹ * ZA) * (G + I)))) =
        ENNReal.ofReal r * ((ENNReal.ofReal (q j) * (ENNReal.ofReal χ * (ZB⁻¹ * ZA))) * (G + I))
          by ac_rfl, hRatio]
  rw [hRearrange, ← mul_left_comm] at hMult
  have hSimple : ENNReal.ofReal (χ ^ r) * n j x ≤
      (c * c) * (G + ENNReal.ofReal (q j) * J + ENNReal.ofReal (q i) * I) := by
    refine hMult.trans (mul_le_mul' le_rfl ?_)
    rw [mul_add (ENNReal.ofReal (q i))]
    have hJ := mul_le_of_le_one_left' (hOne (1 - r) (by linarith only [hr]))
      (a := ENNReal.ofReal (q j) * J)
    have hI := mul_le_of_le_one_left' (hOne r hr₁)
      (a := ENNReal.ofReal (q i) * G + ENNReal.ofReal (q i) * I)
    have hRing := mul_le_of_le_one_left' hqA (a := G)
    exact (add_le_add hJ (hI.trans (add_le_add hRing le_rfl))).trans_eq (by ac_rfl)
  have hFinal := mul_le_mul' (a := ENNReal.ofReal (Real.exp (μ * s))) le_rfl hSimple
  rw [← mul_assoc, hExp, one_mul] at hFinal
  have hReadA : ENNReal.ofReal (q i) * I = ∫⁻ y, g x y * n i y := by
    have hm : Measurable (fun y : Torus b.side ↦ g x y * dA y) := hGx.mul hDA
    dsimp only [I]
    rw [← lintegral_const_mul _ hm]
    apply lintegral_congr
    intro y
    change ENNReal.ofReal (q i) * (g x y * dA y) = g x y * (ENNReal.ofReal (q i) * dA y)
    ac_rfl
  have hReadB : ENNReal.ofReal (q j) * J = ∫⁻ y, g x y * n j y := by
    have hm : Measurable (fun y : Torus b.side ↦ g x y * dB y) := hGx.mul hDB
    dsimp only [J]
    rw [← lintegral_const_mul _ hm]
    apply lintegral_congr
    intro y
    change ENNReal.ofReal (q j) * (g x y * dB y) = g x y * (ENNReal.ofReal (q j) * dB y)
    ac_rfl
  rw [hReadA, hReadB] at hFinal
  rw [← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp (μ * s))) (c * c)] at hFinal
  exact hFinal

set_option maxHeartbeats 1800000 in
/-- The cold dyadic smoothing estimate in the all-sector form used by
the sparse-pressure argument. The vacuum has zero one-body density. -/
theorem boundedColdGaussianSmoothing_allSectors
    (b : Box) (v : BoundedRepulsion) (T : Temperature) (p : ℕ) (hL : 1 ≤ b.side.val)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (μ : ℝ)
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hHeat : ∀ x y, wholePeriodOneParticleFieldKernel b.side (coldDyadicWindow T p / 2)
      (fun z ↦ -f z) (x, y) ≤ c * freeTorusHeatKernel b.side (coldDyadicWindow T p / 2) x y)
    {B G : ℝ}
    (hB : (c * c) * ENNReal.ofReal (Real.exp (μ * coldDyadicWindow T p)) *
      freeTorusHeatKernel b.side (coldDyadicWindow T p) 0 0 ≤ ENNReal.ofReal B)
    (hG : (c * c) * ENNReal.ofReal (Real.exp (μ * coldDyadicWindow T p)) ≤ ENNReal.ofReal G) :
    let q := staticFieldSectorWeight b (.bounded v) T f 1 μ
    let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) :=
      ENNReal.ofReal (q j) * canonicalStaticFieldCutOneBodyDensity (b.withParticles j) (.bounded v) T f 1 x
    ∀ j : Fin (b.particles + 1), ∃ bath : Fin 2 → Fin (b.particles + 1), ∀ᵐ x ∂volume,
      ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
        ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel b.side (coldDyadicWindow T p / 2) x y * ρ (bath k) y := by
  intro q ρ j
  rcases Nat.eq_zero_or_pos j.val with hZero | hPos
  · refine ⟨fun _ ↦ j, Eventually.of_forall fun x ↦ ?_⟩
    have hν : ρ j x = 0 := by
      have hj : j = (0 : Fin (b.particles + 1)) := Fin.ext hZero
      subst j
      simp [ρ, canonicalStaticFieldCutOneBodyDensity, Box.withParticles]
    rw [hν]
    exact zero_le
  · let m := j.val - 1
    have hm : m + 1 = j.val := Nat.sub_add_cancel hPos
    have hm' : m + 1 ≤ b.particles := hm ▸ Nat.le_of_lt_succ j.isLt
    let prev : Fin (b.particles + 1) := ⟨m, by omega⟩
    let curr : Fin (b.particles + 1) := ⟨m + 1, by omega⟩
    let bath : Fin 2 → Fin (b.particles + 1) := Fin.cases curr (fun _ ↦ prev)
    have hj : curr = j := Fin.ext hm
    refine ⟨bath, ?_⟩
    let s := coldDyadicWindow T p
    let l := s / 2
    let D := (c * c) * ENNReal.ofReal (Real.exp (μ * s))
    filter_upwards [ae_boundedColdStaticFieldSectorWeight_mul_density_le_gaussian b v T p hL hm'
      hf hfc hf₀ hfC μ c hc hHeat] with x hx
    let U := ∫⁻ y, freeTorusHeatKernel b.side l x y * ρ curr y
    let V := ∫⁻ y, freeTorusHeatKernel b.side l x y * ρ prev y
    have hDiag : freeTorusHeatKernel b.side s x x = freeTorusHeatKernel b.side s 0 0 := by
      simp only [freeTorusHeatKernel, sub_self, Pi.zero_apply]
    change ρ curr x ≤ D * (freeTorusHeatKernel b.side s x x + U + V) at hx
    rw [hDiag, add_assoc, mul_add] at hx
    rw [← hj, Fin.sum_univ_two]
    exact hx.trans (add_le_add hB (mul_le_mul' hG le_rfl))

end
end BoseEinstein
