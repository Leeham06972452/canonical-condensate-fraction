import BoseEinstein.SparseProbeWarmTiltedEndpointLaw
import BoseEinstein.SparseProbeWarmQuarterSelectionBudget

/-! The far-anchor cardinal is exactly a test of the opposite-cut branches. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private measurable_wholePeriodInteractingFieldKernel from BoseEinstein.SparseFieldTiltedStationarity
open private sum_ite_subtype from BoseEinstein.CanonicalTerminalDistinctCycleKernels

noncomputable section

/-- The two actual displacement tests evaluated as a single indicator. -/
def sparseProbeWarmFarAnchorWeight (L : SideLength) (A : Set (Torus L)) (R : ℝ)
    (x y z : Torus L) : ℝ≥0∞ :=
  if x ∈ A ∧ (R < torusDistance L x y ∨ R < torusDistance L x z) then 1 else 0

theorem measurable_sparseProbeWarmFarAnchorWeight (L : SideLength) {A : Set (Torus L)}
    (hA : MeasurableSet A) (R : ℝ) :
    Measurable (fun p : Torus L × (Torus L × Torus L) ↦ sparseProbeWarmFarAnchorWeight L A R p.1 p.2.1 p.2.2) := by
  let C : Set (Torus L × Torus L) := {p | R < torusDistance L p.1 p.2}
  have hC : MeasurableSet C := (isOpen_lt continuous_const (continuous_torusDistance L)).measurableSet
  have hLeft : MeasurableSet {p : Torus L × (Torus L × Torus L) | R < torusDistance L p.1 p.2.1} :=
    (measurable_fst.prodMk measurable_snd.fst) hC
  have hRight : MeasurableSet {p : Torus L × (Torus L × Torus L) | R < torusDistance L p.1 p.2.2} :=
    (measurable_fst.prodMk measurable_snd.snd) hC
  exact Measurable.ite ((measurable_fst hA).inter (hLeft.union hRight)) measurable_const measurable_const

private theorem sparseProbeWarmAnchorLabel_incoming_apply (b : Box) (k : ℕ)
    (σ : Equiv.Perm (Fin b.particles)) (i : Fin b.particles) :
    wholePeriodCenteredStart σ k (σ i) = (σ ^ k).symm i := by
  change (σ⁻¹ ^ (k + 1)) (σ i) = ((σ ^ k)⁻¹) i
  rw [pow_succ, Equiv.Perm.mul_apply, show σ⁻¹ (σ i) = i from σ.symm_apply_apply i, inv_pow]

set_option maxHeartbeats 2200000 in
/-- The normalized sum of the tested opposite-cut branches counts exactly
the rejected warm old labels, with their true odd-half-period anchors. -/
theorem lintegral_sparseProbeWarm_farOldRoots_eq_oppositeCutBranches (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) {m : ℕ} (coarse : Finset (Child m)) (k : ℕ) (R : ℝ) :
    let t := T.val⁻¹ / 2
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let mark : Fin (2 * k + 1) := ⟨k, by omega⟩
    let F := sparseProbeWarmFarAnchorWeight b.side (exchangeCoarseMeshRegion b.side coarse) R
    (∫⁻ p, (sparseProbeWarmFarOldRoots b coarse k R p).card ∂canonicalStaticFieldTiltedLaw b v T w (-1)) =
      Z⁻¹ * ((b.particles.factorial : ℝ≥0∞)⁻¹ *
        ∑ p : {p : Fin b.particles × Equiv.Perm (Fin b.particles) // halfPieces k < rootedCycleLength p.2 p.1},
          wholePeriodOppositeCutClosedBranch b v t w (2 * k) mark p.val.1 p.val.2 F) := by
  intro t Z mark F
  let K := wholePeriodInteractingFieldKernel b v t w
  let G (σ : Equiv.Perm (Fin b.particles)) (e : LabelledEndpoints b) (i : Fin b.particles) :=
    if halfPieces k < rootedCycleLength σ i then
      let a := wholePeriodCenteredStart σ k i
      F (e.2 i) (e.1 a) (e.1 ((σ ^ halfPieces k) a))
    else 0
  let H (σ : Equiv.Perm (Fin b.particles)) (e : LabelledEndpoints b) (i : Fin b.particles) :=
    if halfPieces k < rootedCycleLength σ i then
      let a := (σ ^ k).symm i
      F (e.1 i) (e.2 a) (e.2 ((σ ^ halfPieces k) a))
    else 0
  have hF := measurable_sparseProbeWarmFarAnchorWeight b.side (measurableSet_exchangeCoarseMeshRegion b.side coarse) R
  have hG (σ : Equiv.Perm (Fin b.particles)) (i : Fin b.particles) : Measurable (fun e ↦ G σ e i) := by
    unfold G
    split
    · let a := wholePeriodCenteredStart σ k i
      have hRead : Measurable (fun e : LabelledEndpoints b ↦
          (e.2 i, e.1 a, e.1 ((σ ^ halfPieces k) a))) :=
        ((measurable_pi_apply i).comp measurable_snd).prodMk (((measurable_pi_apply a).comp measurable_fst).prodMk
          ((measurable_pi_apply ((σ ^ halfPieces k) a)).comp measurable_fst))
      exact hF.comp hRead
    · exact measurable_const
  have hH (σ : Equiv.Perm (Fin b.particles)) (i : Fin b.particles) : Measurable (fun e ↦ H σ e i) := by
    unfold H
    split
    · let a := (σ ^ k).symm i
      have hRead : Measurable (fun e : LabelledEndpoints b ↦
          (e.1 i, e.2 a, e.2 ((σ ^ halfPieces k) a))) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk (((measurable_pi_apply a).comp measurable_snd).prodMk
          ((measurable_pi_apply ((σ ^ halfPieces k) a)).comp measurable_snd))
      exact hF.comp hRead
    · exact measurable_const
  have hCard (p : CanonicalLoopSample b) :
      ((sparseProbeWarmFarOldRoots b coarse k R p).card : ℝ≥0∞) = ∑ i, G p.1 p.2.1 i := by
    rw [sparseProbeWarmFarOldRoots, canonicalTerminalLongLabels, Finset.filter_filter, ← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i _
    unfold G F sparseProbeWarmFarAnchorWeight sparseProbeWarmOldAnchor canonicalPhaseZeroPosition
    have hSides : (∃ d, R < torusDistance b.side (p.2.1.2 i)
        (p.2.1.1 (sparseProbeWarmAnchorLabel b k d p i))) ↔
        R < torusDistance b.side (p.2.1.2 i) (p.2.1.1 (wholePeriodCenteredStart p.1 k i)) ∨
          R < torusDistance b.side (p.2.1.2 i) (p.2.1.1 ((p.1 ^ halfPieces k) (wholePeriodCenteredStart p.1 k i))) := by
      rw [Fin.exists_fin_two]
      rfl
    by_cases hi : halfPieces k < rootedCycleLength p.1 i <;> simp [hi, hSides]
  have hReindex (σ : Equiv.Perm (Fin b.particles)) (e : LabelledEndpoints b) :
      (∑ i, G σ e i) = ∑ i, H σ (wholePeriodHalfRerootEndpoints b σ e) i := by
    rw [← Equiv.sum_comp σ (G σ e)]
    apply Finset.sum_congr rfl
    intro i _
    have hCycle : rootedCycleLength σ (σ i) = rootedCycleLength σ i := by
      simp only [rootedCycleLength_eq_card_sameCycle, Equiv.Perm.sameCycle_apply_left]
    simp only [G, H, hCycle, sparseProbeWarmAnchorLabel_incoming_apply, wholePeriodHalfRerootEndpoints_apply,
      relabelConfiguration_apply]
  simp_rw [hCard]
  rw [lintegral_sparseProbeWarmTilted_endpoints b v T hZ hw hC
    (fun σ ↦ Finset.measurable_fun_sum _ (fun i _ ↦ hG σ i))]
  have hShift (σ : Equiv.Perm (Fin b.particles)) :
      (∫⁻ e, K e * K (e.1, relabelConfiguration b σ e.2) * (∑ i, G σ e i) ∂EndpointVolume b) =
        ∫⁻ e, K e * K (e.1, relabelConfiguration b σ e.2) * (∑ i, H σ e i) ∂EndpointVolume b := by
    simp_rw [hReindex]
    exact lintegral_sparseProbeWarmKernelPair_halfReroot b v t hw σ (fun e ↦ ∑ i, H σ e i)
  change (Z⁻¹ * _) * (∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ e,
    K e * K (e.1, relabelConfiguration b σ e.2) * (∑ i, G σ e i) ∂EndpointVolume b) = _
  simp_rw [hShift]
  rw [mul_assoc]
  congr 1
  apply congrArg (fun a : ℝ≥0∞ ↦ (b.particles.factorial : ℝ≥0∞)⁻¹ * a)
  let J (σ : Equiv.Perm (Fin b.particles)) (e : LabelledEndpoints b) :=
    K e * K (e.1, relabelConfiguration b σ e.2)
  have hJ (σ : Equiv.Perm (Fin b.particles)) : Measurable (J σ) :=
    (measurable_wholePeriodInteractingFieldKernel b v hw t).mul
      ((measurable_wholePeriodInteractingFieldKernel b v hw t).comp
        (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd)))
  change (∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ e, J σ e * ∑ i, H σ e i ∂EndpointVolume b) = _
  simp_rw [Finset.mul_sum]
  have hSwap (σ : Equiv.Perm (Fin b.particles)) :
      (∫⁻ e, ∑ i, J σ e * H σ e i ∂EndpointVolume b) =
        ∑ i, ∫⁻ e, J σ e * H σ e i ∂EndpointVolume b :=
    lintegral_finsetSum _ (fun i _ ↦ (hJ σ).mul (hH σ i))
  simp_rw [hSwap]
  let L (p : Fin b.particles × Equiv.Perm (Fin b.particles)) := ∫⁻ e, J p.2 e * H p.2 e p.1 ∂EndpointVolume b
  let Cbr (p : Fin b.particles × Equiv.Perm (Fin b.particles)) :=
    wholePeriodOppositeCutClosedBranch b v t w (2 * k) mark p.1 p.2 F
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := L)]
  change (∑ p, L p) = ∑ p : {p : Fin b.particles × Equiv.Perm (Fin b.particles) //
    halfPieces k < rootedCycleLength p.2 p.1}, Cbr p.val
  rw [← sum_ite_subtype (fun p : Fin b.particles × Equiv.Perm (Fin b.particles) ↦
    halfPieces k < rootedCycleLength p.2 p.1) Cbr]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hLong : halfPieces k < rootedCycleLength p.2 p.1
  · rw [ite_eq_left hLong]
    have hTerm : (fun e ↦ J p.2 e * H p.2 e p.1) = fun e ↦
        J p.2 e * F (e.1 p.1) (e.2 ((p.2 ^ k).symm p.1)) (e.2 ((p.2 ^ halfPieces k) ((p.2 ^ k).symm p.1))) := by
      funext e
      simp only [H, ite_eq_left hLong]
    have hMeas₀ : Measurable (fun e ↦ J p.2 e * H p.2 e p.1) := (hJ p.2).mul (hH p.2 p.1)
    have hMeas := hTerm ▸ hMeas₀
    change (∫⁻ e, J p.2 e * H p.2 e p.1 ∂EndpointVolume b) = _
    rw [hTerm, lintegral_prod _ hMeas.aemeasurable]
    rfl
  · simp [L, H, hLong]

end
end BoseEinstein
