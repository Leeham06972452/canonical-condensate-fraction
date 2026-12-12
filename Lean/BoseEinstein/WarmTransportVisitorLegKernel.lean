import BoseEinstein.WarmTransportVisitorFirstMoment
import BoseEinstein.CanonicalWholePeriodSegmentRemoval
import BoseEinstein.CanonicalColdWeightedBridgeSplit
import BoseEinstein.LongProbeReroot

/-! The free half-path test remaining after removing a physical leg. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private wholePeriodRemovedHalfPaths_eq_restrict from BoseEinstein.CanonicalWholePeriodSegmentRemoval

noncomputable section

/-- The two half bridges of a removed leg, testing only its first half. -/
def warmVisitorLegKernel (L : SideLength) (t : ℝ)
    (g : ConfigurationPath 1 L → ℝ≥0∞) (x y : Torus L) : ℝ≥0∞ :=
  let B : Box := ⟨1, L⟩
  ∫⁻ Z : Configuration B, bridgeEndpointKernel B t g (Z, fun _ ↦ x) *
    bridgeEndpointKernel B t (fun _ ↦ 1) (Z, fun _ ↦ y)

theorem measurable_warmVisitorLegKernel (L : SideLength) (t : ℝ)
    {g : ConfigurationPath 1 L → ℝ≥0∞} (hg : Measurable g) :
    Measurable (Function.uncurry (warmVisitorLegKernel L t g)) := by
  let B : Box := ⟨1, L⟩
  let Ω := (Torus L × Torus L) × Configuration B
  have h₁ : Measurable (fun p : Ω ↦ (p.2, fun _ : Fin 1 ↦ p.1.1)) :=
    measurable_snd.prodMk (Measurable.of_eval fun _ ↦ measurable_fst.fst)
  have h₂ : Measurable (fun p : Ω ↦ (p.2, fun _ : Fin 1 ↦ p.1.2)) :=
    measurable_snd.prodMk (Measurable.of_eval fun _ ↦ measurable_fst.snd)
  exact (((measurable_bridgeEndpointKernel B t hg).comp h₁).mul
    ((measurable_bridgeEndpointKernel B t measurable_const).comp h₂)).lintegral_prod_right'

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
private theorem lintegral_freeLoopBranchWeight_mark (B : Box) (t : ℝ)
    {g : ConfigurationPath B.particles B.side → ℝ≥0∞} (hg : Measurable g) (P : LabelledEndpoints B) :
    (∫⁻ r, freeLoopBranchWeight B t P r * g (loopBranchPath B t P r) ∂loopBranchReference B) =
      bridgeEndpointKernel B t g P := by
  let f (r : LoopBranch B) := freeLoopBranchWeight B t P r * g (loopBranchPath B t P r)
  have hPin : Measurable (fun r : LoopBranch B ↦ (P, r)) := measurable_const.prodMk measurable_id
  have hPath : Measurable (loopBranchPath B t P) := by
    change Measurable ((fun q : LabelledEndpoints B × LoopBranch B ↦ loopBranchPath B t q.1 q.2) ∘
      (fun r : LoopBranch B ↦ (P, r)))
    exact (measurable_loopBranchPath B t).comp hPin
  have hTest : Measurable (fun r : LoopBranch B ↦ g (loopBranchPath B t P r)) := hg.comp hPath
  have hf : Measurable f := (measurable_freeLoopBranchWeight_fixed B t P).mul hTest
  change (∫⁻ r, f r ∂Measure.count.prod (coordinateBridge B.particles)) = _
  rw [lintegral_prod f hf.aemeasurable]
  calc
    _ = ∫⁻ n : Direction B → ℤ, displacementPDF B t (windingDisplacement B P n) *
        bridgeWeightAverage B t g P.1 (windingDisplacement B P n) ∂Measure.count := by
      apply lintegral_congr
      intro n
      have h : Measurable (fun β : CoordinatePaths B.particles ↦
          g (bridgeTrajectory B t ((windingDisplacement B P n, β), P.1))) :=
        hg.comp ((continuous_bridgeTrajectory B t).measurable.comp
          ((measurable_const.prodMk measurable_id).prodMk measurable_const))
      exact lintegral_const_mul (displacementPDF B t (windingDisplacement B P n)) h
    _ = _ := lintegral_count _

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Remove one leg in a fixed closing permutation. The exact interacting
bath remains, and the tested half path contributes its free leg kernel. -/
theorem lintegral_fixedPermutationLoopMeasure_singleHalf_le_legKernel
    (b : Box) (v : Interaction) (T : Temperature) {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) {g : ConfigurationPath 1 b.side → ℝ≥0∞} (hg : Measurable g) :
    let t := T.val⁻¹ / 2
    let A := b.withParticles m
    let E := splitCycleConfiguration b e
    let i := e (.inr 0)
    (∫⁻ p, g (MarkedSegment.singleSegment (canonicalLoopHalfPath b T false (σ, p)) i)
      ∂fixedPermutationLoopMeasure b v t σ) ≤
      ∫⁻ Y : Configuration b, wholePeriodBathEndpointKernel A v t (E Y).1 (E (relabelConfiguration b σ Y)).1 *
        warmVisitorLegKernel b.side t g (Y i) (Y (σ i)) := by
  intro t A E i
  let B := b.withParticles 1
  let D := splitLoopEndpoints b e
  let F (P : LabelledEndpoints b) (r : LoopBranch B × LoopBranch B) :=
    g (wholePeriodRemovedHalfPaths b t e σ P r).1
  have hF : Measurable (Function.uncurry F) :=
    hg.comp (measurable_wholePeriodRemovedHalfPaths b t e σ).fst
  have hRemove := lintegral_fixedPermutationLoopMeasure_removeWholeLegs b v
    (div_nonneg (inv_nonneg.mpr T.property.le) (by norm_num) : 0 ≤ t) e σ hF
  have hRead (p : LoopPathSample b) :
      F p.1 (wholePeriodRemovedBranchRecords b e p.2) =
        g (MarkedSegment.singleSegment (canonicalLoopHalfPath b T false (σ, p)) i) := by
    dsimp only [F]
    rw [wholePeriodRemovedHalfPaths_eq_restrict]
    congr 1
    apply ContinuousMap.ext
    intro u
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  simp_rw [hRead] at hRemove
  let K := bridgeEndpointKernel B t g
  let H := bridgeEndpointKernel B t (fun _ ↦ 1)
  let G (p : Configuration b × Configuration B) :=
    K (p.2, fun _ ↦ p.1 i) * H (p.2, fun _ ↦ p.1 (σ i))
  have hK : Measurable K := measurable_bridgeEndpointKernel B t hg
  have hH : Measurable H := measurable_bridgeEndpointKernel B t measurable_const
  have hG : Measurable G := (hK.comp (measurable_snd.prodMk (Measurable.of_eval
    fun _ ↦ (measurable_pi_apply i).comp measurable_fst))).mul
      (hH.comp (measurable_snd.prodMk (Measurable.of_eval
        fun _ ↦ (measurable_pi_apply (σ i)).comp measurable_fst)))
  have hPair (P : LabelledEndpoints b) :
      let Q := (P.1, relabelConfiguration b σ P.2)
      (∫⁻ r, (freeLoopBranchWeight B t (D P).2 r.1 *
        freeLoopBranchWeight B t (D Q).2 r.2) * F P r
        ∂(loopBranchReference B).prod (loopBranchReference B)) = G (P.2, (E P.1).2) := by
    intro Q
    let W (r : LoopBranch B) := freeLoopBranchWeight B t (D P).2 r *
      g (loopBranchPath B t (D P).2 r)
    let U (r : LoopBranch B) := freeLoopBranchWeight B t (D Q).2 r
    have hPin : Measurable (fun r : LoopBranch B ↦ ((D P).2, r)) := measurable_const.prodMk measurable_id
    have hPath : Measurable (loopBranchPath B t (D P).2) := by
      change Measurable ((fun q : LabelledEndpoints B × LoopBranch B ↦ loopBranchPath B t q.1 q.2) ∘
        (fun r : LoopBranch B ↦ ((D P).2, r)))
      exact (measurable_loopBranchPath B t).comp hPin
    have hTest : Measurable (fun r : LoopBranch B ↦ g (loopBranchPath B t (D P).2 r)) := by
      let w : ConfigurationPath B.particles B.side → ℝ≥0∞ := g
      have hw : Measurable w := hg
      change Measurable (w ∘ loopBranchPath B t (D P).2)
      exact hw.comp hPath
    have hW : Measurable W := (measurable_freeLoopBranchWeight_fixed B t _).mul hTest
    have hU : Measurable U := measurable_freeLoopBranchWeight_fixed B t _
    calc
      _ = ∫⁻ r, W r.1 * U r.2 ∂(loopBranchReference B).prod (loopBranchReference B) := by
        apply lintegral_congr
        intro r
        change (_ * _) * g (loopBranchPath B t (D P).2 r.1) = _
        unfold W U
        ac_rfl
      _ = K (D P).2 * H (D Q).2 := by
        rw [lintegral_prod_mul hW.aemeasurable hU.aemeasurable]
        change (∫⁻ r, W r ∂loopBranchReference B) * (∫⁻ r, U r ∂loopBranchReference B) = _
        rw [show (∫⁻ r, W r ∂loopBranchReference B) = K (D P).2 from lintegral_freeLoopBranchWeight_mark B t hg _,
          show (∫⁻ r, U r ∂loopBranchReference B) = H (D Q).2 from by
            simpa only [mul_one] using lintegral_freeLoopBranchWeight_mark B t (g := fun _ ↦ 1) measurable_const _]
      _ = _ := by
        have hP (j : Fin 1) : (D P).2.2 j = P.2 i := by
          obtain rfl : j = 0 := Subsingleton.elim _ _
          simp only [D, splitLoopEndpoints_snd, restrictEndpoints, restrictConfiguration, i, Function.comp_apply]
        have hQ (j : Fin 1) : (D Q).2.2 j = P.2 (σ i) := by
          obtain rfl : j = 0 := Subsingleton.elim _ _
          simp only [D, Q, splitLoopEndpoints_snd, restrictEndpoints, restrictConfiguration, i,
            Function.comp_apply, relabelConfiguration_apply]
        change K ((E P.1).2, (D P).2.2) * H ((E P.1).2, (D Q).2.2) = _
        rw [funext hP, funext hQ]
  refine hRemove.trans_eq ?_
  have hEnd := lintegral_wholePeriodBath_midpoint b v t e σ hG
  refine (lintegral_congr fun P ↦ ?_).trans hEnd
  change _ * _ = _ * G (P.2, (E P.1).2)
  rw [hPair]
  simp only [splitLoopEndpoints_fst, restrictEndpoints, splitCycleConfiguration_fst, t]

end
end BoseEinstein
