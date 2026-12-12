import BoseEinstein.SparseProbeWarmHardSphereGain
import BoseEinstein.SparseProbeWholePeriodReadout

/-! Pull the finite exterior-dependent replant gain through the actual
root disintegration and sum it in the tilted closed law. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private weighedTest from BoseEinstein.OpenArmWholePeriodStitchedLaw

noncomputable section

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- An exterior-measurable finite gain is constant throughout a
physical root fibre. -/
theorem sparseWholePeriodRootMass_exterior_mul (root : s.Active) (v : Interaction)
    (G : s.SparseRootExterior root → ℝ≥0∞)
    (f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) (hG : G (z, ξ) ≠ ∞) :
    s.sparseWholePeriodRootMass root v (fun p ↦ G (s.sparseRootExterior root p) * f p) z ξ =
      G (z, ξ) * s.sparseWholePeriodRootMass root v f z ξ := by
  have hArm (x : Torus b.side) (ω : s.ArmArray) :
      s.fullArmTest v (fun p ↦ G (s.sparseRootExterior root p) * f p) (s.sparseRootInsert root z x) ω ξ =
        G (z, ξ) * s.fullArmTest v f (s.sparseRootInsert root z x) ω ξ := by
    let p := s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))
    let A := wholePeriodChronologicalInteraction b v s.halfTime.val p.2
    change A * (G (s.sparseRootExterior root p) * f p) = G (z, ξ) * (A * f p)
    rw [show s.sparseRootExterior root p = (z, ξ) from s.sparseRootExterior_reconstruct root z x ξ ω]
    ac_rfl
  unfold sparseWholePeriodRootMass
  simp_rw [hArm, lintegral_const_mul' _ _ hG]
  have hMul (x : Torus b.side) (Y : ℝ≥0∞) :
      s.armHeat (s.sparseRootInsert root z x) * (G (z, ξ) * Y) =
        G (z, ξ) * (s.armHeat (s.sparseRootInsert root z x) * Y) := by ac_rfl
  simp_rw [hMul, lintegral_const_mul' _ _ hG]

end OpenArmWholePeriodStitch

set_option maxHeartbeats 1900000 in
/-- An exterior-dependent physical gain can be integrated against the
old tilted closed law, with the true long-root count as its target. -/
theorem lintegral_sparseWholePeriodTiltedLaw_exteriorGain_le (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) (k : ℕ) {D : Set (Torus b.side)} (hD : MeasurableSet D)
    (old : Fin b.particles → Equiv.Perm (Fin b.particles) → LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (hOld : ∀ i σ, Measurable (old i σ))
    (G : ∀ (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (hσ : halfPieces k < rootedCycleLength σ i),
      (sparseWholePeriodStitch b T k σ i hσ).SparseRootExterior (sparseWholePeriodActiveRoot b T k σ i hσ) → ℝ≥0∞)
    (hG : ∀ i σ hσ, Measurable (G i σ hσ)) (hGfinite : ∀ i σ hσ e, G i σ hσ e ≠ ∞)
    (hLocal : ∀ i σ (hσ : halfPieces k < rootedCycleLength σ i),
      let s := sparseWholePeriodStitch b T k σ i hσ
      let root := sparseWholePeriodActiveRoot b T k σ i hσ
      ∀ z ξ, G i σ hσ (z, ξ) * s.sparseWholePeriodRootMass root v
        (sparseWholePeriodTiltedTest b T w (old i σ)) z ξ ≤
        s.sparseWholePeriodRootMass root v (sparseWholePeriodTiltedTest b T w (s.sparseWholePeriodRootIn root D)) z ξ) :
    let d := sparseWholePeriodHalfTime T
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    (∑ i : Fin b.particles, ∫⁻ p,
      if hσ : halfPieces k < rootedCycleLength p.1 i then
        let s := sparseWholePeriodStitch b T k p.1 i hσ
        let root := sparseWholePeriodActiveRoot b T k p.1 i hσ
        let x := fixedTwoCutChronologicalPaths b d (Equiv.refl _) p.1 p.2
        G i p.1 hσ (s.sparseRootExterior root x) * old i p.1 x
      else 0 ∂μ) ≤
      ∫⁻ p, ((canonicalTerminalLongLabels b D (halfPieces k) p).card : ℝ≥0∞) ∂μ := by
  intro d μ
  let f (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b × WholePeriodPathArray b) :=
    if hσ : halfPieces k < rootedCycleLength σ i then
      let s := sparseWholePeriodStitch b T k σ i hσ
      let root := sparseWholePeriodActiveRoot b T k σ i hσ
      G i σ hσ (s.sparseRootExterior root p) * old i σ p
    else 0
  have hf (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) : Measurable (f i σ) := by
    unfold f
    split
    · rename_i hσ
      exact ((hG i σ hσ).comp ((sparseWholePeriodStitch b T k σ i hσ).measurable_sparseRootExterior
        (sparseWholePeriodActiveRoot b T k σ i hσ))).mul (hOld i σ)
    · exact measurable_const
  have hShort (i : Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (hi : rootedCycleLength σ i ≤ halfPieces k)
      (p : LabelledEndpoints b × WholePeriodPathArray b) : f i σ p = 0 := by
    unfold f
    simp only [not_lt.mpr hi, dite_false]
  refine lintegral_sparseWholePeriodTiltedLaw_rootGains_le b v T hZ hw hC k hD f hf hShort ?_
  intro i σ hσ s root z ξ
  have hEq : sparseWholePeriodTiltedTest b T w (f i σ) = fun p ↦ G i σ hσ (s.sparseRootExterior root p) *
      sparseWholePeriodTiltedTest b T w (old i σ) p := by
    funext p
    simp only [sparseWholePeriodTiltedTest, f, hσ, dite_true, s, root]
    ac_rfl
  rw [hEq, s.sparseWholePeriodRootMass_exterior_mul root v _ _ z ξ (hGfinite i σ hσ (z, ξ))]
  exact hLocal i σ hσ z ξ

end
end BoseEinstein
