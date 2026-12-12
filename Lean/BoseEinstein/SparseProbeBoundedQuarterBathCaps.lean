import BoseEinstein.SparseFieldBoundedQuarterWideCaps
import BoseEinstein.SparseProbeBathBoundedBufferedBound
import BoseEinstein.SparseProbeBathDensityCap

/-! The buffered bath and its translated density cap for the exact bounded quarter field. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private measurable_wholePeriodCutDensity from BoseEinstein.SparseFieldWholePeriodDensitySmoothing

noncomputable section

/-- The common-translate cap is preserved by heat smoothing on any positive clock. -/
theorem BoundedQuarterWideDensityCaps.sum_smoothedBathDensity_le
    {b : Box} {a : BoundedRepulsion} {T : Temperature} {n : ℕ} {S : Finset (Child n)}
    {ε μ distance A : ℝ} {I : Type*} [Fintype I] {reference : I → Torus b.side}
    (h : BoundedQuarterWideDensityCaps b a T S ε μ distance reference A) (hA : 0 ≤ A)
    {buffer : ℝ} (hBuffer : 0 < buffer) (j : Fin (b.particles + 1))
    (center : I → Torus b.side) (hNear : ∀ i, torusDistance b.side (reference i) (center i) ≤ distance)
    (z : Torus b.side) :
    let v := Interaction.bounded a
    let w := sparseProbeQuarterField b.side S ε
    let q (j : Fin (b.particles + 1)) := ENNReal.ofReal (staticFieldSectorWeight b v T w (-1) μ j)
    let prev : Fin (b.particles + 1) := ⟨j.val - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩
    (∑ i, sparseProbeSmoothedBathDensity (b.withParticles j) v T w buffer (q j) (q prev) (z + center i)) ≤
      (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A) := by
  intro v w q prev
  let B := b.withParticles j
  have hw : Measurable w := sparseProbeQuarterField_measurable b.side S ε
  have hNow : Measurable (canonicalStaticFieldCutOneBodyDensity B v T w (-1)) :=
    measurable_wholePeriodCutDensity B v T hw
  have hPrev : Measurable (canonicalStaticFieldCutOneBodyDensity (B.withParticles (B.particles - 1)) v T w (-1)) :=
    measurable_wholePeriodCutDensity (B.withParticles (B.particles - 1)) v T hw
  refine (sparseProbe_sum_smoothedBathDensity_le B v T w hBuffer (q j) (q prev) center hNow hPrev
    _ _ (h.1 j center hNear) (h.1 prev center hNear) z).trans_eq ?_
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat, two_mul, mul_add, mul_add, mul_one]

set_option maxHeartbeats 1300000 in
/-- The physical bounded quarter-field bath is dominated on every sufficiently
short positive bin, with a common-translate cap for its actual two-sector
envelope at the same buffer chosen in the domination estimate. -/
theorem exists_sparseProbeBoundedQuarterBath_le_uniform_of_wideDensityCaps
    {b₀ M : ℝ} (h₀ : 0 < b₀) (hM : 0 ≤ M) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (b : Box) (a : BoundedRepulsion) (T : Temperature)
      {n m : ℕ} (hm : m + 1 ≤ b.particles) (S : Finset (Child n)) {ε μ distance A : ℝ},
      0 ≤ ε → μ ≤ M → 0 ≤ A → b₀ ≤ T.val⁻¹ → 2 * b₀ ≤ b.side.val ^ 2 →
      ∀ {I : Type*} [Fintype I] (reference : I → Torus b.side),
      BoundedQuarterWideDensityCaps b a T S ε μ distance reference A →
      ∀ (branch : Bool) (a₀ d : Time), (a₀ : ℝ) < 1 → 0 < (d : ℝ) →
      let s := sparseProbeBathBinDuration T a₀ d
      s ≤ b₀ / 4 →
      let B := b.withParticles (m + 1)
      let v := Interaction.bounded a
      let w := sparseProbeQuarterField b.side S ε
      let q := staticFieldSectorWeight b v T w (-1) μ
      let qA := ENNReal.ofReal (q ⟨m, by omega⟩)
      let qB := ENNReal.ofReal (q ⟨m + 1, by omega⟩)
      ∃ δ : ℝ, b₀ / 8 ≤ δ ∧ δ ≤ b₀ ∧
        let D := sparseProbeSmoothedBathDensity B v T w δ qB qA
        (sparseProbeBathIntensity B v T w qB branch a₀ d ≤
          K • (sparseProbeFreeBathLaw B.side s D false + sparseProbeFreeBathLaw B.side s D true)) ∧
        ∀ (center : I → Torus b.side),
          (∀ i, torusDistance b.side (reference i) (center i) ≤ distance) →
          ∀ z : Torus b.side, (∑ i, D (z + center i)) ≤ (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A) := by
  obtain ⟨K, hK, hDom⟩ := exists_sparseProbeBoundedBathIntensity_le_uniform h₀ hM
  refine ⟨K, hK, ?_⟩
  intro b a T n m hm S ε μ distance A hε hμ hA hβ hSide I _ reference hCap branch a₀ d ha₁ hd₀ s hs
    B v w q qA qB
  let C := ε / (torusMeshWidth b.side n) ^ 2
  let f (x : Torus b.side) := C - w x
  have hf : Measurable f := measurable_const.sub (sparseProbeQuarterField_measurable b.side S ε)
  have hfc : ∀ᵐ x ∂volume, ContinuousAt f x :=
    (sparseProbeQuarterField_ae_continuousAt b.side S ε).mono fun _ hx ↦ continuousAt_const.sub hx
  have hf₀ (x) : 0 ≤ f x := sub_nonneg.mpr (sparseProbeQuarterField_le b.side S hε x)
  have hfC (x) : f x ≤ C := sub_le_self _ (sparseProbeQuarterField_nonneg b.side S hε x)
  have hw : (fun x ↦ C - f x) = w := by
    funext x
    exact sub_sub_cancel _ _
  have h := hDom b hm a T hβ hSide hf hfc hf₀ hfC hμ branch a₀ d ha₁ hd₀ hs
  dsimp only at h
  rw [hw] at h
  obtain ⟨δ, hlo, hhi, hBound⟩ := h
  have hδ : 0 < δ := (by positivity : 0 < b₀ / 8).trans_le hlo
  refine ⟨δ, hlo, hhi, hBound, fun center hNear z ↦ ?_⟩
  exact hCap.sum_smoothedBathDensity_le hA hδ ⟨m + 1, by omega⟩ center hNear z

end
end BoseEinstein
