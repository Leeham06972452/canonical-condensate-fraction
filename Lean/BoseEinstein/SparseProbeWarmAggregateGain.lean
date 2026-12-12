import BoseEinstein.SparseProbeWarmGainAverage
import BoseEinstein.SparseProbeWarmDisjointReadout

/-! Integrate the exterior gains in a fixed physical sector and account
for the same bath loss as the canonical bath estimate. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical
noncomputable section

/-- The finite exterior gain uses the clipped mass after the actual bath
contact loss. The dry mass includes the field, self and winding factors. -/
def sparseProbeWarmExteriorGain {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
    [Subsingleton s.Active] (root : s.Active) (D : Set (Torus b.side)) (R mass : ℝ) (c : ℝ≥0∞)
    (e : s.SparseRootExterior root) : ℝ≥0∞ :=
  c * ENNReal.ofReal (max 0 (mass - (s.sparseWholePeriodCenteredBathLoss root R D e).toReal))

theorem measurable_sparseProbeWarmExteriorGain {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)
    [Subsingleton s.Active] (root : s.Active) (D : Set (Torus b.side)) (R mass : ℝ) (c : ℝ≥0∞) :
    Measurable (sparseProbeWarmExteriorGain s root D R mass c) :=
  measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_const.max
    (measurable_const.sub (ENNReal.measurable_toReal.comp (s.measurable_sparseWholePeriodCenteredBathLoss root R D)))))

set_option maxHeartbeats 2300000 in
/-- The dry proposal contribution from retained old roots is bounded
by the actual long-root count plus the normalized bath error. -/
theorem sparseProbeWarm_retainedGain_le_longCount_add_bath {I : Type*} [Fintype I]
    (b : Box) (a : SideLength) (T : Temperature) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (k : ℕ) (D : I → Set (Torus b.side)) (hD : ∀ i, MeasurableSet (D i))
    (hDisj : Pairwise (fun i j ↦ Disjoint (D i) (D j))) (q c : ℝ≥0∞) (hc : c ≠ ∞) (mass : ℝ)
    (roots : I → CanonicalLoopSample b → Finset (Fin b.particles))
    (hRoots : ∀ i r, MeasurableSet {p | r ∈ roots i p})
    (hLong : ∀ i p r, r ∈ roots i p → halfPieces k < rootedCycleLength p.1 r)
    (old : I → Fin b.particles → Equiv.Perm (Fin b.particles) → LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (hOld : ∀ i r σ, Measurable (old i r σ))
    (hRecord : ∀ i r (p : CanonicalLoopSample b),
      old i r p.1 (fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) p.1 p.2) =
        if r ∈ roots i p then 1 else 0)
    (hLocal : ∀ i r σ (hσ : halfPieces k < rootedCycleLength σ r),
      let s := sparseWholePeriodStitch b T k σ r hσ
      let root := sparseWholePeriodActiveRoot b T k σ r hσ
      ∀ z ξ, sparseProbeWarmExteriorGain s root (D i) a.val mass c (z, ξ) *
        s.sparseWholePeriodRootMass root (.hardSphere a) (sparseWholePeriodTiltedTest b T w (old i r σ)) z ξ ≤
        s.sparseWholePeriodRootMass root (.hardSphere a)
          (sparseWholePeriodTiltedTest b T w (s.sparseWholePeriodRootIn root (D i))) z ξ) :
    let μ := canonicalStaticFieldTiltedLaw b (.hardSphere a) T w (-1)
    (c * ENNReal.ofReal mass) * (∑ i, q * ∫⁻ p, ((roots i p).card : ℝ≥0∞) ∂μ) ≤
      q * (∫⁻ p, ((canonicalTerminalLongLabels b (⋃ i, D i) (halfPieces k) p).card : ℝ≥0∞) ∂μ) +
      c * (∑ i, q * ∫⁻ p, ∑ r ∈ roots i p, sparseProbeWarmCanonicalBathError b T k p r (D i) a.val ∂μ) := by
  intro μ
  let bath (i : I) (r : Fin b.particles) (p : CanonicalLoopSample b) :=
    sparseProbeWarmCanonicalBathError b T k p r (D i) a.val
  let A (i : I) (r : Fin b.particles) (p : CanonicalLoopSample b) :=
    c * ENNReal.ofReal (max 0 (mass - (bath i r p).toReal))
  have hBath (i : I) (r : Fin b.particles) : Measurable (bath i r) :=
    measurable_sparseProbeWarmCanonicalBathError b T k r (D i) a.val
  have hA (i : I) (r : Fin b.particles) : Measurable (A i r) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_const.max
      (measurable_const.sub (ENNReal.measurable_toReal.comp (hBath i r)))))
  refine (sparseProbeWarm_averagedGain_add_bath μ q c hc mass roots hRoots bath hBath).trans ?_
  refine add_le_add ?_ le_rfl
  rw [lintegral_canonicalTerminalLongLabels_iUnion b D hD hDisj, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  gcongr 1
  change (∫⁻ p, ∑ r ∈ roots i p, A i r p ∂μ) ≤ _
  have hEq (p : CanonicalLoopSample b) : (∑ r ∈ roots i p, A i r p) =
      ∑ r : Fin b.particles, if r ∈ roots i p then A i r p else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [hEq]
  rw [lintegral_finsetSum _ (fun r _ ↦ (hA i r).ite (hRoots i r) measurable_const)]
  refine le_trans (le_of_eq ?_) (lintegral_sparseWholePeriodTiltedLaw_exteriorGain_le b (.hardSphere a) T hZ hw hC k
    (hD i) (old i) (hOld i) (fun r σ hσ ↦ sparseProbeWarmExteriorGain
      (sparseWholePeriodStitch b T k σ r hσ) (sparseWholePeriodActiveRoot b T k σ r hσ) (D i) a.val mass c)
    (fun r σ hσ ↦ measurable_sparseProbeWarmExteriorGain _ _ _ _ _ _)
    (fun r σ hσ e ↦ ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) (hLocal i))
  apply Finset.sum_congr rfl
  intro r _
  apply lintegral_congr
  intro p
  by_cases hr : r ∈ roots i p
  · have hσ := hLong i p r hr
    simp only [hr, hσ, ite_true, dite_true, hRecord, mul_one, A, sparseProbeWarmExteriorGain]
    rw [sparseWholePeriodCenteredBathLoss_eq_canonical]
  · simp only [hr, ite_false, hRecord, mul_zero, dite_eq_ite, ite_self]

end
end BoseEinstein
