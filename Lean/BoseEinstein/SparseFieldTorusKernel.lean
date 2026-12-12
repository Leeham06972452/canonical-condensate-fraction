import BoseEinstein.SparseSiteTorusEnvelope
import BoseEinstein.SparseFieldBridgeExponential

/-! Signed bridge kernel domination for the physical sparse torus envelope. -/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- A field of size `ε / r²` times the physical sparse envelope changes
free bridge heat kernels by a uniform geometric factor. -/
theorem exists_uniform_sparseTorusEnvelope_heatKernel_le {C : ℝ≥0∞} (hC : C ≠ ∞)
    {ν : ℝ} (hν : ν < 1) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧
      ∀ {ι : Type*} [Fintype ι] (L : SideLength) (z : ι → Torus L) {r K t ε : ℝ},
        0 < r → r ≤ K → 4 * K < L.val → 0 < t → t ≤ 4 * K ^ 2 → 0 ≤ ε →
        SparseTorusGrowth L z r K C ν →
        ∀ (w : Torus L → ℝ), Measurable w →
          (∀ x, ENNReal.ofReal |w x| ≤ ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope L r z x) →
        ∀ e : LabelledEndpoints ⟨1, L⟩,
          bridgeEndpointKernel ⟨1, L⟩ t
            (fun γ ↦ ENNReal.ofReal (Real.exp (-(t * ∫ u : Time, w (γ u 0))))) e ≤
          freeTorusHeatKernel L t (e.1 0) (e.2 0) * (1 - ENNReal.ofReal ε * A)⁻¹ := by
  let d := 3 - ν
  let B := sparseTorusEnvelopeWeight * (C * ENNReal.ofReal (2 ^ ν))
  let M := B * ENNReal.ofReal (2 ^ ν)
  let D := 4 * (1 + (d / 2 - 1)⁻¹)
  let H := B + bridgeKatoGaussianConstant * M
  have hd : 2 < d := by dsimp [d]; linarith
  have hD : 0 ≤ D := by
    have : 0 < d / 2 - 1 := by linarith
    dsimp [D]
    positivity
  have hBfin : B ≠ ∞ :=
    ENNReal.mul_ne_top sparseTorusEnvelopeWeight_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
  have hMfin : M ≠ ∞ := ENNReal.mul_ne_top hBfin ENNReal.ofReal_ne_top
  have hHfin : H ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hBfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMfin⟩
  refine ⟨H * ENNReal.ofReal D, ENNReal.mul_ne_top hHfin ENNReal.ofReal_ne_top, ?_⟩
  intro ι _ L z r K t ε hr hrK hSide ht hT hε hz w hw hDom e
  obtain ⟨hBound, hMass⟩ := sparseTorusEnvelope_bounds L z hr hrK hSide hz
  have h := bridgeEndpointKernel_sparseFieldPotential_le L ht hT hr (hr.le.trans hrK) hd
    (measurable_sparseTorusEnvelope L r z) B M hBound hBfin hMass
    (ENNReal.ofReal (ε / r ^ 2)) ENNReal.ofReal_ne_top hw hDom e
  have hScale : ENNReal.ofReal (ε / r ^ 2) * sparseFieldKatoBound r d B M =
      ENNReal.ofReal ε * (H * ENNReal.ofReal D) := by
    rw [ofReal_div_sq_mul_sparseFieldKatoBound hε hr]
    change H * ENNReal.ofReal (4 * ε * (1 + (d / 2 - 1)⁻¹)) =
      ENNReal.ofReal ε * (H * ENNReal.ofReal D)
    rw [show 4 * ε * (1 + (d / 2 - 1)⁻¹) = ε * D by dsimp only [D]; ring,
      ENNReal.ofReal_mul hε]
    ac_rfl
  exact h.trans_eq (by rw [hScale])

end
end BoseEinstein

