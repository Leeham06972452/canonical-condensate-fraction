import BoseEinstein.SparseFieldHardSphereQuarterWideCaps
import BoseEinstein.SparseFieldHardSphereQuarterBathCap
import BoseEinstein.SparseProbeBathBufferClock

/-! Use the actual hard-sphere quarter-field density at the buffer
selected by the uniform one-path bath theorem. -/

namespace BoseEinstein

open MeasureTheory GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1500000 in
/-- On each short positive bin of the hard-sphere tilted bath, the
same measurable two-sector envelope gives both path domination and
the pointwise common-translate density cap. -/
theorem exists_sparseProbeHardSphereQuarterBath_le_uniform_of_wideDensityCaps
    {b₀ M : ℝ} (h₀ : 0 < b₀) (hM : 0 ≤ M) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (b : Box) (a : SideLength) (T : Temperature)
      {n m : ℕ} (hm : m + 1 ≤ b.particles) (S : Finset (Child n)) {ε μ distance A : ℝ},
      0 ≤ ε → μ ≤ M → 0 ≤ A → b₀ ≤ T.val⁻¹ → 2 * b₀ ≤ b.side.val ^ 2 →
      0 < interactionPartitionFunction b (.hardSphere a) T →
      0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T →
      0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T →
      ∀ {I : Type*} [Fintype I] (reference : I → Torus b.side),
      SparseProbeQuarterWideDensityCaps b a T S ε μ distance reference A →
      ∀ (branch : Bool) (a₀ d : Time), (a₀ : ℝ) < 1 → 0 < (d : ℝ) →
      let s := sparseProbeBathBinDuration T a₀ d
      s ≤ b₀ / 4 →
      let B := b.withParticles (m + 1)
      let v := Interaction.hardSphere a
      let w := sparseProbeQuarterField b.side S ε
      let q := staticFieldSectorWeight b v T w (-1) μ
      let qA := ENNReal.ofReal (q ⟨m, by omega⟩)
      let qB := ENNReal.ofReal (q ⟨m + 1, by omega⟩)
      ∃ δ : ℝ, b₀ / 8 ≤ δ ∧ δ ≤ b₀ ∧
        let D := sparseProbeSmoothedBathDensity B v T w δ qB qA
        Measurable D ∧
        (sparseProbeBathIntensity B v T w qB branch a₀ d ≤
          K • (sparseProbeFreeBathLaw B.side s D false + sparseProbeFreeBathLaw B.side s D true)) ∧
        ∀ (center : I → Torus b.side),
          (∀ i, torusDistance b.side (reference i) (center i) ≤ distance) →
          ∀ z : Torus b.side, (∑ i, D (z + center i)) ≤ (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A) := by
  obtain ⟨K, hK, hDom⟩ := exists_sparseProbeHardSphereBathIntensity_le_uniform h₀ hM
  refine ⟨K, hK, ?_⟩
  intro b a T n m hm S ε μ distance A hε hμ hA hβ hSide hZ hZA hZB I _ reference hCap branch a₀ d ha₁ hd₀ s hs
    B v w q qA qB
  let C := ε / (torusMeshWidth b.side n) ^ 2
  let f (x : Torus b.side) := C - w x
  have hw : Measurable w := sparseProbeQuarterField_measurable b.side S ε
  have hf : Measurable f := measurable_const.sub hw
  have hfc : ∀ᵐ x ∂volume, ContinuousAt f x :=
    (sparseProbeQuarterField_ae_continuousAt b.side S ε).mono fun _ hx ↦ continuousAt_const.sub hx
  have hf₀ (x) : 0 ≤ f x := sub_nonneg.mpr (sparseProbeQuarterField_le b.side S hε x)
  have hfC (x) : f x ≤ C := sub_le_self _ (sparseProbeQuarterField_nonneg b.side S hε x)
  have hF : (fun x ↦ C - f x) = w := funext (fun _ ↦ sub_sub_cancel _ _)
  have h := hDom b hm a T hβ hSide hZ hZA hZB hf hfc hf₀ hfC hμ branch a₀ d ha₁ hd₀ hs
  dsimp only at h
  rw [hF] at h
  obtain ⟨δ, hlo, hhi, hBound⟩ := h
  have hδ : 0 < δ := (by positivity : 0 < b₀ / 8).trans_le hlo
  refine ⟨δ, hlo, hhi, measurable_sparseProbeSmoothedBathDensity B v T hw δ qB qA, hBound, fun center hNear z ↦ ?_⟩
  exact sparseProbeQuarter_sum_smoothedBathDensity_le b a T S ε μ center A hA hδ
    (fun j ↦ hCap.1 j center hNear) ⟨m + 1, by omega⟩ z

end
end BoseEinstein
