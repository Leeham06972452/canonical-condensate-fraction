import BoseEinstein.SparseProbeBathHardSphereBufferedBound
import BoseEinstein.SparseFieldSmoothingClocks
import BoseEinstein.SparseFieldSmoothingGaussian

/-! A comparable microscopic dyadic buffer with a uniform free return bound. -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

/-- Enlarge each sufficiently short bin to a dyadic arc, with two equal
buffers whose duration stays in a fixed interval. -/
theorem exists_sparseProbeBathBufferClock (T : Temperature) {b₀ s : ℝ}
    (h₀ : 0 < b₀) (hβ : b₀ ≤ T.val⁻¹) (hs : 0 ≤ s) (hs' : s ≤ b₀ / 4) :
    ∃ p : ℕ, ∃ δ : ℝ, b₀ / 8 ≤ δ ∧ δ ≤ b₀ ∧ δ + (s + δ) = coldDyadicWindow T p ∧
      coldDyadicWindow T p ≤ 2 * b₀ := by
  let K := Real.sqrt b₀
  have hK : 0 < K := Real.sqrt_pos.2 h₀
  have hKsq : K ^ 2 = b₀ := Real.sq_sqrt h₀.le
  obtain ⟨p, hLo, hHi, _⟩ := exists_sparseFieldDyadicClock T hK (by rwa [hKsq])
  rw [hKsq] at hLo hHi
  let δ := (coldDyadicWindow T p - s) / 2
  exact ⟨p, δ, by dsimp only [δ]; linarith only [hLo, hs'],
    by dsimp only [δ]; linarith only [hHi, hs], by dsimp only [δ]; ring, by linarith only [hHi]⟩

/-- Across this buffer interval, the physical torus return kernel is
bounded uniformly in the size of every sufficiently large torus. -/
theorem exists_sparseProbeBathBufferReturnBound {b₀ : ℝ} (h₀ : 0 < b₀) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (L : SideLength), 2 * b₀ ≤ L.val ^ 2 →
      ∀ {δ : ℝ}, b₀ / 8 ≤ δ → δ ≤ b₀ → ∀ x : Torus L, freeTorusHeatKernel L (δ + δ) x x ≤ K := by
  obtain ⟨A, hA, hHeat⟩ := exists_sparseField_freeTorusHeatKernel_gaussian_bound
  let K := ENNReal.ofReal (A / (Real.sqrt (b₀ / 4)) ^ 3)
  refine ⟨K, ENNReal.ofReal_ne_top, ?_⟩
  intro L hSide δ hLo hHi x
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hLo
  refine (hHeat L (add_pos hδ hδ) (show δ + δ ≤ L.val ^ 2 from
    (by linarith only [hHi] : δ + δ ≤ 2 * b₀).trans hSide) x x).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hSqrt : Real.sqrt (b₀ / 4) ≤ Real.sqrt (δ + δ) :=
    Real.sqrt_le_sqrt (by linarith only [hLo])
  have hDen : 0 < (Real.sqrt (b₀ / 4)) ^ 3 := pow_pos (Real.sqrt_pos.2 (by positivity)) _
  have hRatio : A / (Real.sqrt (δ + δ)) ^ 3 ≤ A / (Real.sqrt (b₀ / 4)) ^ 3 :=
    div_le_div_of_nonneg_left hA hDen (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrt 3)
  have hExp : Real.exp (-(torusDistance L x x) ^ 2 / (8 * (δ + δ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (mul_le_of_le_one_right (by positivity) hExp).trans hRatio

/-- A uniform bound for the actual hard-sphere bath at every small
positive bin, with the density smoothed at a comparable buffer duration. -/
theorem exists_sparseProbeHardSphereBathIntensity_le_uniform {b₀ M : ℝ} (h₀ : 0 < b₀) (hM : 0 ≤ M) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (b : Box) {m : ℕ} (hm : m + 1 ≤ b.particles)
      (a : {a : ℝ // 0 < a}) (T : Temperature), b₀ ≤ T.val⁻¹ → 2 * b₀ ≤ b.side.val ^ 2 →
      0 < interactionPartitionFunction b (.hardSphere a) T →
      0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T →
      0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T →
      ∀ {f : Torus b.side → ℝ}, Measurable f → (∀ᵐ x ∂volume, ContinuousAt f x) →
      ∀ {C : ℝ}, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ C) →
      ∀ {μ : ℝ}, μ ≤ M → ∀ (branch : Bool) (a₀ d : Time), (a₀ : ℝ) < 1 → 0 < (d : ℝ) →
      let s := sparseProbeBathBinDuration T a₀ d
      s ≤ b₀ / 4 →
      let B := b.withParticles (m + 1)
      let v := Interaction.hardSphere a
      let w (x : Torus b.side) := C - f x
      let q := staticFieldSectorWeight b v T w (-1) μ
      let qA := ENNReal.ofReal (q ⟨m, by omega⟩)
      let qB := ENNReal.ofReal (q ⟨m + 1, by omega⟩)
      ∃ δ : ℝ, b₀ / 8 ≤ δ ∧ δ ≤ b₀ ∧
        let D := sparseProbeSmoothedBathDensity B v T w δ qB qA
        sparseProbeBathIntensity B v T w qB branch a₀ d ≤
          K • (sparseProbeFreeBathLaw B.side s D false + sparseProbeFreeBathLaw B.side s D true) := by
  obtain ⟨R, hR, hReturn⟩ := exists_sparseProbeBathBufferReturnBound h₀
  let K := ENNReal.ofReal (Real.exp (M * (2 * b₀))) * (2 * (1 + R))
  have hK : K ≠ ∞ := by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hR⟩))
  refine ⟨K, hK, ?_⟩
  intro b m hm a T hβ hSide hZ hZA hZB f hf hfc C hf₀ hfC μ hμ branch a₀ d ha₁ hd₀ s hs B v w q qA qB
  have hs₀ : 0 ≤ s := mul_nonneg (mul_nonneg (div_nonneg (inv_nonneg.mpr T.property.le)
    (by norm_num)) (sub_nonneg.mpr ha₁.le)) hd₀.le
  obtain ⟨p, δ, hLo, hHi, hTime, hT⟩ := exists_sparseProbeBathBufferClock T h₀ hβ hs₀ hs
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hLo
  refine ⟨δ, hLo, hHi, ?_⟩
  intro D
  have hBound := sparseProbeHardSphereBathIntensity_le_smoothed b hm a T p hZ hZA hZB hf hfc
    hf₀ hfC μ branch a₀ d ha₁ hd₀ hδ hTime R (hReturn b.side hSide hLo hHi)
  refine hBound.trans ?_
  have hFactor : ENNReal.ofReal (Real.exp (μ * coldDyadicWindow T p)) * (2 * (1 + R)) ≤ K := by
    apply mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) le_rfl
    exact (mul_le_mul_of_nonneg_right hμ (coldDyadicWindow_pos T p).le).trans
      (mul_le_mul_of_nonneg_left hT hM)
  intro S
  rw [Measure.smul_apply, Measure.smul_apply]
  exact mul_le_mul' hFactor le_rfl

end BoseEinstein
