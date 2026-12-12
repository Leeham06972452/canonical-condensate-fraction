import BoseEinstein.SparseFieldWholePeriodRemoval
import BoseEinstein.CanonicalWholePeriodCenteredRemoval
import BoseEinstein.SparseFieldTiltedStationarity

/-! Keep a marked half-period cut and both boundary pins of a deleted warm arc. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private lintegral_split_phase wholePeriodPhaseEquiv measurePreserving_wholePeriodPhaseEquiv
  wholePeriodSplicePermutation_power_inr wholePeriodSplicePermutation_power_end
  from BoseEinstein.SparseFieldWholePeriodRemoval
open private measurable_wholePeriodInteractingFieldKernel from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

/-- Test the opposite cut at the specified midpoint vertex of a whole-period
arc. The two endpoint positions are available to the same test. -/
def wholePeriodOppositeCutArcWeight (L : SideLength) (q : ℕ) (t : ℝ) (w : Torus L → ℝ)
    (mark : Fin (q + 1)) (F : Torus L → Torus L → Torus L → ℝ≥0∞) (y z : Torus L) : ℝ≥0∞ :=
  let A : Box := ⟨q + 1, L⟩
  ∫⁻ p : Configuration A × BathConfiguration A 0,
    wholePeriodPinnedEndpointPair A (wholePeriodFreeFieldKernel A t w) (finRotate (q + 1)) 0 y z p *
      F (p.1 mark) y z ∂(volume.prod volume)

/-- A closed branch read from the boundary cut of the deleted arc. The
observed root is on the opposite cut, with one half-period on each side
between it and the adjacent boundary-cut vertices. -/
def wholePeriodOppositeCutClosedBranch (b : Box) (v : Interaction) (t : ℝ) (w : Torus b.side → ℝ)
    (q : ℕ) (mark : Fin (q + 1)) (r : Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (F : Torus b.side → Torus b.side → Torus b.side → ℝ≥0∞) : ℝ≥0∞ :=
  let start := (σ ^ mark.val).symm r
  ∫⁻ X : Configuration b, ∫⁻ Y : Configuration b,
    wholePeriodInteractingFieldKernel b v t w (X, Y) *
      wholePeriodInteractingFieldKernel b v t w (X, relabelConfiguration b σ Y) *
      F (X r) (Y start) (Y ((σ ^ (q + 1)) start))

set_option maxHeartbeats 1100000 in
private theorem wholePeriodOppositeCutClosedBranch_le_openPairing (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {m q : ℕ} (e : Fin m ⊕ Fin (q + 1) ≃ Fin b.particles)
    (τ : Equiv.Perm (Fin m)) (r : Fin m) (mark : Fin (q + 1))
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {F : Torus b.side → Torus b.side → Torus b.side → ℝ≥0∞}
    (hF : Measurable (fun p : Torus b.side × (Torus b.side × Torus b.side) ↦ F p.1 p.2.1 p.2.2)) :
    wholePeriodOppositeCutClosedBranch b v t w q mark (e (.inr mark)) (wholePeriodSplicePermutation e τ r) F ≤
      ∫⁻ p : Torus b.side × Torus b.side,
        wholePeriodOpenBathWeight (b.withParticles m) v t w r τ p.1 p.2 *
          wholePeriodOppositeCutArcWeight b.side q t w mark F p.2 p.1 ∂(volume.prod volume) := by
  let B := b.withParticles m
  let A := b.withParticles (q + 1)
  let Q := Torus b.side × Torus b.side
  let D := BathConfiguration B r × BathConfiguration A 0
  let ν := (volume : Measure (BathConfiguration B r)).prod (volume : Measure (BathConfiguration A 0))
  let R := wholePeriodPhaseEquiv b e r
  let σ := wholePeriodSplicePermutation e τ r
  let K := wholePeriodInteractingFieldKernel b v t w
  have hStart : (σ ^ mark.val).symm (e (.inr mark)) = e (.inr 0) := by
    rw [← wholePeriodSplicePermutation_power_inr e τ r mark]
    exact Equiv.symm_apply_apply _ _
  have hEnd : (σ ^ (q + 1)) (e (.inr 0)) = e (.inl r) :=
    wholePeriodSplicePermutation_power_end e τ r
  let H (X Y : Configuration b) :=
    K (X, Y) * K (X, relabelConfiguration b σ Y) * F (X (e (.inr mark))) (Y (e (.inr 0))) (Y (e (.inl r)))
  have hK : Measurable K := measurable_wholePeriodInteractingFieldKernel b v hw t
  let read (p : LabelledEndpoints b) : Torus b.side × (Torus b.side × Torus b.side) :=
    (p.1 (e (.inr mark)), p.2 (e (.inr 0)), p.2 (e (.inl r)))
  have hRead : Measurable read := ((measurable_pi_apply (e (.inr mark))).comp measurable_fst).prodMk
    (((measurable_pi_apply (e (.inr 0))).comp measurable_snd).prodMk
      ((measurable_pi_apply (e (.inl r))).comp measurable_snd))
  have hH : Measurable (Function.uncurry H) :=
    (hK.mul (hK.comp (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd)))).mul
      (hF.comp hRead)
  unfold wholePeriodOppositeCutClosedBranch
  simp only [show wholePeriodSplicePermutation e τ r = σ from rfl, hStart, hEnd]
  change (∫⁻ X : Configuration b, ∫⁻ Y : Configuration b, Function.uncurry H (X, Y)) ≤ _
  rw [lintegral_split_phase volume volume (volume.prod volume) ν R
    (measurePreserving_wholePeriodPhaseEquiv b e r) hH]
  apply lintegral_mono
  intro yz
  let g (p : Configuration A × BathConfiguration A 0) := F (p.1 mark) yz.2 yz.1
  let readArc (p : Configuration A × BathConfiguration A 0) : Torus b.side × (Torus b.side × Torus b.side) :=
    (p.1 mark, yz.2, yz.1)
  have hReadArc : Measurable readArc := ((measurable_pi_apply mark).comp measurable_fst).prodMk measurable_const
  have hg : Measurable g := hF.comp hReadArc
  refine le_trans (le_of_eq ?_)
    (wholePeriod_lintegral_pinnedSplice_le_openBath_mul_arc b v ht e τ r hw hC yz.2 yz.1 hg)
  apply lintegral_congr
  intro X
  apply lintegral_congr
  intro p
  let E := splitCycleConfiguration b e
  have hInv : (R.symm (yz, p)) = E.symm ((splitRootConfiguration B r).symm (yz.1, p.1),
      (splitRootConfiguration A 0).symm (yz.2, p.2)) := rfl
  have hReadArcLabel (Z : Configuration b) (j : Fin (q + 1)) : (E Z).2 j = Z (e (.inr j)) := by
    rw [show E = splitCycleConfiguration b e from rfl, splitCycleConfiguration_snd]
    rfl
  have hReadBathLabel (Z : Configuration b) : (E Z).1 r = Z (e (.inl r)) := by
    rw [show E = splitCycleConfiguration b e from rfl, splitCycleConfiguration_fst]
    rfl
  have hArc : R.symm (yz, p) (e (.inr 0)) = yz.2 := by
    rw [← hReadArcLabel (R.symm (yz, p)) 0, hInv, MeasurableEquiv.apply_symm_apply]
    exact mergeRootConfiguration_root A 0 yz.2 p.2
  have hBath : R.symm (yz, p) (e (.inl r)) = yz.1 := by
    rw [← hReadBathLabel (R.symm (yz, p)), hInv, MeasurableEquiv.apply_symm_apply]
    exact mergeRootConfiguration_root B r yz.1 p.1
  change H X (R.symm (yz, p)) = _
  dsimp only [H]
  rw [hArc, hBath, ← hReadArcLabel X mark, hInv]

set_option maxHeartbeats 900000 in
/-- All long branches admit the exact residual-sector factorial even with a
test of the two warm anchors and the intervening opposite-cut root. -/
theorem wholePeriodOppositeCut_longBranches_le_openPairing (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {m q : ℕ} (hN : m + (q + 1) = b.particles) (mark : Fin (q + 1))
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {F : Torus b.side → Torus b.side → Torus b.side → ℝ≥0∞}
    (hF : Measurable (fun p : Torus b.side × (Torus b.side × Torus b.side) ↦ F p.1 p.2.1 p.2.2)) :
    (b.particles.factorial : ℝ≥0∞)⁻¹ *
      (∑ p : {p : Fin b.particles × Equiv.Perm (Fin b.particles) // q + 1 < rootedCycleLength p.2 p.1},
        wholePeriodOppositeCutClosedBranch b v t w q mark p.val.1 p.val.2 F) ≤
      (m.factorial : ℝ≥0∞)⁻¹ *
        ∑ p : Fin m × Equiv.Perm (Fin m), ∫⁻ yz : Torus b.side × Torus b.side,
          wholePeriodOpenBathWeight (b.withParticles m) v t w p.1 p.2 yz.1 yz.2 *
            wholePeriodOppositeCutArcWeight b.side q t w mark F yz.2 yz.1 ∂(volume.prod volume) := by
  refine wholePeriod_sum_longBranches_le hN mark _ _ (fun a p ↦ ?_)
  rw [wholePeriodSpliceEquivAt_apply]
  simpa only [wholePeriodLabels_inr] using wholePeriodOppositeCutClosedBranch_le_openPairing b v ht
    (wholePeriodLabels hN a) p.2 p.1 mark hw hC hF

end
end BoseEinstein
