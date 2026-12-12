import BoseEinstein.SparseProbeWholePeriodField

/-! An exterior-dependent survival gain is integrated in the original warm path law. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

abbrev SparseRootExterior (root : s.Active) :=
  (s.RootRemovedExposed root → Torus b.side) × s.ExteriorArray

/-- Extract all vertices and paths that are fixed while replanting a root. -/
def sparseRootExterior (root : s.Active) (p : LabelledEndpoints b × WholePeriodPathArray b) :
    s.SparseRootExterior root :=
  ((s.splitRootExposed root (s.vertexRecords p.1).2).2, (s.pathRecords p.2).2)

theorem measurable_sparseRootExterior (root : s.Active) : Measurable (s.sparseRootExterior root) :=
  ((s.splitRootExposed root).measurable.snd.comp (s.vertexRecords.measurable.snd.comp measurable_fst)).prodMk
    (s.pathRecords.measurable.snd.comp measurable_snd)

@[simp] theorem sparseRootExterior_reconstruct (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (x : Torus b.side) (ξ : s.ExteriorArray) (ω : s.ArmArray) :
    s.sparseRootExterior root (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))) = (z, ξ) := by
  simp only [sparseRootExterior, reconstruct, MeasurableEquiv.apply_symm_apply, sparseRootInsert]

/-- The actual phase-zero point is precisely the volume coordinate restored
when rebuilding the two physical bridges. -/
theorem sparseRootPosition_reconstruct (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (x : Torus b.side) (ξ : s.ExteriorArray) (ω : s.ArmArray) :
    (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))).1.2 (s.first root.val) = x := by
  let e := (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))).1
  have h := s.vertexRecords_exposed e (s.rootExposedVertex root)
  have hv : (s.vertexRecords e).2 = s.sparseRootInsert root z x := by
    simp only [e, reconstruct, MeasurableEquiv.apply_symm_apply]
  rw [hv] at h
  rw [sparseRootInsert, s.insertRootExposed_root] at h
  simpa only [e, rootExposedVertex, wholePeriodVertexPosition, ite_true, relabelConfiguration_apply] using h.symm

private theorem sparseWholePeriodRootMass_mul_exterior (root : s.Active) (v : Interaction)
    (old : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (gain : s.SparseRootExterior root → ℝ≥0∞)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray)
    (hGain : gain (z, ξ) ≠ ∞) :
    s.sparseWholePeriodRootMass root v (fun p ↦ gain (s.sparseRootExterior root p) * old p) z ξ =
      gain (z, ξ) * s.sparseWholePeriodRootMass root v old z ξ := by
  unfold sparseWholePeriodRootMass
  rw [← lintegral_const_mul' _ _ hGain]
  apply lintegral_congr
  intro x
  rw [mul_left_comm, ← lintegral_const_mul' _ _ hGain]
  congr 1
  apply lintegral_congr
  intro ω
  simp only [fullArmTest, stitchedTest]
  change wholePeriodChronologicalInteraction b v s.halfTime.val
       (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))).2 *
      (gain (s.sparseRootExterior root (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω)))) *
        old (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω)))) =
    gain (z, ξ) * (wholePeriodChronologicalInteraction b v s.halfTime.val
      (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))).2 *
      old (s.reconstruct (s.sparseRootInsert root z x, (ξ, ω))))
  rw [s.sparseRootExterior_reconstruct, mul_left_comm]

/-- An exterior-dependent retention factor is tested against the true old
root rather than against a law conditioned on the new proposal. -/
theorem lintegral_fixedTwoCutLoopMeasure_sparseWholePeriod_gain
    [Fintype s.Exposed] [Fintype s.Exterior] (root : s.Active) (v : Interaction)
    {old new : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞}
    (hOld : Measurable old) (hNew : Measurable new)
    {gain : s.SparseRootExterior root → ℝ≥0∞} (hGain : Measurable gain) (hTop : ∀ e, gain e ≠ ∞)
    (hLocal : ∀ z ξ, gain (z, ξ) * s.sparseWholePeriodRootMass root v old z ξ ≤
      s.sparseWholePeriodRootMass root v new z ξ) :
    let a := fixedTwoCutChronologicalPaths b s.halfTime s.first s.second
    let μ := fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second
    (∫⁻ p, gain (s.sparseRootExterior root (a p)) * old (a p) ∂μ) ≤ ∫⁻ p, new (a p) ∂μ := by
  exact s.lintegral_fixedTwoCutLoopMeasure_sparseWholePeriod_compare root v
    ((hGain.comp (s.measurable_sparseRootExterior root)).mul hOld) hNew
    fun z ξ ↦ (s.sparseWholePeriodRootMass_mul_exterior root v old gain z ξ (hTop (z, ξ))).trans_le (hLocal z ξ)

end
end BoseEinstein.OpenArmWholePeriodStitch

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The distinguished physical root in the singleton window of a long cycle. -/
def sparseWholePeriodActiveRoot (b : Box) (T : Temperature) (k : ℕ)
    (σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (hLong : halfPieces k < rootedCycleLength σ root) :
    (sparseWholePeriodStitch b T k σ root hLong).Active := ⟨root, Finset.mem_singleton_self root⟩

/-- The chronological test weight used in the actual tilted canonical law. -/
def sparseWholePeriodTiltedTest (b : Box) (T : Temperature) (w : Torus b.side → ℝ)
    (F : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (p : LabelledEndpoints b × WholePeriodPathArray b) : ℝ≥0∞ :=
  sparseWholePeriodFieldWeight b (sparseWholePeriodHalfTime T).val w p.2 * F p

theorem measurable_sparseWholePeriodTiltedTest (b : Box) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w)
    {F : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞} (hF : Measurable F) :
    Measurable (sparseWholePeriodTiltedTest b T w F) :=
  ((measurable_sparseWholePeriodFieldWeight b _ hw).comp measurable_snd).mul hF

set_option maxHeartbeats 950000 in
/-- Integrate conditional replant comparisons on every long cycle under
the actual normalized sparse-field probability. The old test has zero
weight on short cycles. -/
theorem lintegral_sparseWholePeriodFieldTiltedLaw_root_compare (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) (k : ℕ) (root : Fin b.particles)
    {old new : Equiv.Perm (Fin b.particles) → LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞}
    (hOld : ∀ σ, Measurable (old σ)) (hNew : ∀ σ, Measurable (new σ))
    (hShort : ∀ σ, rootedCycleLength σ root ≤ halfPieces k → ∀ p, old σ p = 0)
    (hLocal : ∀ σ (hσ : halfPieces k < rootedCycleLength σ root),
      let s := sparseWholePeriodStitch b T k σ root hσ
      let i := sparseWholePeriodActiveRoot b T k σ root hσ
      ∀ z ξ, s.sparseWholePeriodRootMass i v (sparseWholePeriodTiltedTest b T w (old σ)) z ξ ≤
        s.sparseWholePeriodRootMass i v (sparseWholePeriodTiltedTest b T w (new σ)) z ξ) :
    let d := sparseWholePeriodHalfTime T
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    (∫⁻ p, old p.1 (fixedTwoCutChronologicalPaths b d (Equiv.refl _) p.1 p.2) ∂μ) ≤
      ∫⁻ p, new p.1 (fixedTwoCutChronologicalPaths b d (Equiv.refl _) p.1 p.2) ∂μ := by
  intro d μ
  change (∫⁻ p, _ ∂canonicalStaticFieldTiltedLaw b v T w (-1)) ≤ ∫⁻ p, _ ∂canonicalStaticFieldTiltedLaw b v T w (-1)
  rw [lintegral_sparseWholePeriodFieldTiltedLaw b v T hZ hw hC hOld,
    lintegral_sparseWholePeriodFieldTiltedLaw b v T hZ hw hC hNew]
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply Finset.sum_le_sum
  intro σ _
  by_cases hσ : halfPieces k < rootedCycleLength σ root
  · let s := sparseWholePeriodStitch b T k σ root hσ
    let i := sparseWholePeriodActiveRoot b T k σ root hσ
    let _ : Fintype s.Exposed := Fintype.ofFinite s.Exposed
    let _ : Fintype s.Exterior := Fintype.ofFinite s.Exterior
    exact s.lintegral_fixedTwoCutLoopMeasure_sparseWholePeriod_compare i v
      (measurable_sparseWholePeriodTiltedTest b T hw (hOld σ))
      (measurable_sparseWholePeriodTiltedTest b T hw (hNew σ)) (hLocal σ hσ)
  · simp only [hShort σ (le_of_not_gt hσ), mul_zero, lintegral_zero, zero_le]

end
end BoseEinstein
