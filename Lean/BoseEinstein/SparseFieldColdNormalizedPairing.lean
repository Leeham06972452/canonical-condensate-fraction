import BoseEinstein.SparseFieldColdGaussianEdges
import BoseEinstein.SparseFieldColdRawSingletonProduct

/-! The normalization of the physical hard-sphere cold Gaussian pairing. -/

namespace BoseEinstein
open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

set_option maxHeartbeats 6300000 in
theorem normalized_staticFieldColdOneBodyPairing_eq_raw (b : Box) (m : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (p : ℕ)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (z : Torus b.side) :
    let B := b.withParticles (m + 1)
    let v := Interaction.hardSphere a
    let s := coldDyadicWindow T p
    let l := s / 2
    let Z := canonicalStaticFieldLoopMeasure B v T f 1 univ
    let g (x : Torus b.side) := freeTorusHeatKernel b.side l x z
    let split : Fin m ⊕ Fin 1 ≃ Fin B.particles := finSumFinEquiv
    ((m + 1 : ℕ) : ℝ≥0∞) * Z⁻¹ * staticFieldColdOneBodyPairing B v T split l (fun x ↦ -f x) z =
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * (∫ y : LabelledEndpoints B,
        (symmetrizedAttractiveKernel B v (T.val⁻¹ - s) f y : ℂ) *
          coldAttractiveSingletonSmearedTest b m a s f (fun x ↦ (g x).toReal) y ∂EndpointVolume B).re / Z.toReal) := by
  intro B v s l Z g split
  have hl : 0 < l := half_pos (coldDyadicWindow_pos T p)
  have hShort : l < T.val⁻¹ / 2 := div_lt_div_of_pos_right (coldDyadicWindow_lt_period T p) (by norm_num)
  have hT : l + l = s := add_halves s
  have hG : (fun x : Torus b.side ↦ ((freeTorusHeatKernel b.side l z x).toReal : ℂ)) =
      fun x ↦ ((g x).toReal : ℂ) := by
    funext x
    exact congrArg (fun q : ℝ≥0∞ ↦ (q.toReal : ℂ)) (freeTorusHeatKernel_symm b.side l z x)
  have h := staticFieldColdOneBodyPairing_neg_eq_rawSingletonProduct b m v T hl hShort hf hf₀ hfC z
  dsimp only at h
  change staticFieldColdOneBodyPairing B v T split l (fun x ↦ -f x) z = _ at h
  rw [hT, hG] at h
  let J : ℝ := (∫ y : LabelledEndpoints B, (symmetrizedAttractiveKernel B v (T.val⁻¹ - s) f y : ℂ) *
    coldAttractiveSingletonSmearedTest b m a s f (fun x ↦ (g x).toReal) y ∂EndpointVolume B).re
  change _ = ENNReal.ofReal J at h
  change _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * J / Z.toReal)
  have hZ := staticProbeAttractiveLoopMass_pos_lt_top B v T hZB hf hf₀ hfC
  change 0 < Z ∧ Z < ∞ at hZ
  have hZ' : 0 < Z.toReal := ENNReal.toReal_pos hZ.1.ne' hZ.2.ne
  have hInv : Z⁻¹ = ENNReal.ofReal (Z.toReal)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hZ', ENNReal.ofReal_toReal hZ.2.ne]
  have hN : ((m + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((m + 1 : ℕ) : ℝ) := by rw [ENNReal.ofReal_natCast]
  rw [h, hInv, hN, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hZ'.le))]
  congr 1
  rw [div_eq_mul_inv]
  ring

end
end BoseEinstein
