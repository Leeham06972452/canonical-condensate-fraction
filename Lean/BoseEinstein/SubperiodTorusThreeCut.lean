import BoseEinstein.SubperiodTorusCut
import Mathlib.Probability.Kernel.Composition.Prod

/-! # Three adjacent pinned torus path pieces -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- At the two physical subperiod joints, the unnormalized pinned law
has two volume integrations, three free heat factors, and the product
of the three adjacent pinned path laws. -/
theorem freePinnedPathLaw_subperiodThreeCut (b : Box) {l m r : ℝ}
    (hl : 0 < l) (hm : 0 < m) (hr : 0 < r)
    (e : LabelledEndpoints b) {f : SubperiodThreeCutPaths b → ℝ≥0∞} (hf : Measurable f) :
    let K (t : ℝ) := bridgeEndpointKernel b t (fun _ ↦ 1)
    let P (t : ℝ) := freePinnedPathLaw b t
    let t := l + (m + r)
    let u := subperiodCutTime l (m + r) hl (add_pos hm hr)
    let v := subperiodCutTime m r hm hr
    K t e * (∫⁻ ω, f (subperiodCutTail b v (subperiodCutPaths b u ω)) ∂P t e) =
      ∫⁻ Y, ∫⁻ Z, (K l (e.1, Y) * (K m (Y, Z) * K r (Z, e.2))) *
        ∫⁻ p, f (Y, (p.1, (Z, p.2))) ∂(P l (e.1, Y)).prod ((P m (Y, Z)).prod (P r (Z, e.2))) := by
  intro K P t u v
  rw [freePinnedPathLaw_subperiodCut b hl (add_pos hm hr) e (f := fun p ↦ f (subperiodCutTail b v p))
    (hf.comp (measurable_subperiodCutTail b v))]
  apply lintegral_congr
  intro Y
  let Path := ConfigurationPath b.particles b.side
  let μ := P l (e.1, Y)
  let ν := P (m + r) (Y, e.2)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_freePinnedPathLaw b hl (e.1, Y)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_freePinnedPathLaw b (add_pos hm hr) (Y, e.2)
  let G (p : Path × Path) := f (Y, (p.1, subperiodCutPaths b v p.2))
  have hG : Measurable G :=
    hf.comp (measurable_const.prodMk (measurable_fst.prodMk ((measurable_subperiodCutPaths b v).comp measurable_snd)))
  let H (Z : Configuration b) (ω : Path) :=
    (K m (Y, Z) * K r (Z, e.2)) *
      ∫⁻ p, f (Y, (ω, (Z, p))) ∂(P m (Y, Z)).prod (P r (Z, e.2))
  have hH : Measurable (Function.uncurry H) := by
    let a (q : Configuration b × Path) := (Y, q.1)
    let c (q : Configuration b × Path) := (q.1, e.2)
    have ha : Measurable a := measurable_const.prodMk measurable_fst
    have hc : Measurable c := measurable_fst.prodMk measurable_const
    let κ := (freePinnedPathKernel b m).comap a ha
    let η := (freePinnedPathKernel b r).comap c hc
    have : IsMarkovKernel (freePinnedPathKernel b m) := freePinnedPathKernel_isMarkov b hm
    have : IsMarkovKernel (freePinnedPathKernel b r) := freePinnedPathKernel_isMarkov b hr
    have : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel ((freePinnedPathKernel b m).comap a ha))
    have : IsMarkovKernel η := inferInstanceAs (IsMarkovKernel ((freePinnedPathKernel b r).comap c hc))
    have hF : Measurable (fun qp : (Configuration b × Path) × (Path × Path) ↦
        f (Y, (qp.1.2, (qp.1.1, qp.2)))) :=
      hf.comp (measurable_const.prodMk (measurable_fst.snd.prodMk
        (measurable_fst.fst.prodMk measurable_snd)))
    have hI := hF.lintegral_kernel_prod_right' (κ := κ.prod η)
    have hHeat : Measurable (fun q : Configuration b × Path ↦ K m (a q) * K r (c q)) :=
      ((measurable_bridgeEndpointKernel b m measurable_const).comp ha).mul
        ((measurable_bridgeEndpointKernel b r measurable_const).comp hc)
    have hI' : Measurable (fun q : Configuration b × Path ↦
        ∫⁻ p, f (Y, (q.2, (q.1, p))) ∂(P m (Y, q.1)).prod (P r (q.1, e.2))) := by
      convert hI using 1
      funext q
      rw [Kernel.prod_apply κ η]
      rfl
    exact hHeat.mul hI'
  change (K l (e.1, Y) * K (m + r) (Y, e.2)) * (∫⁻ p, G p ∂μ.prod ν) = _
  rw [lintegral_prod G hG.aemeasurable, mul_assoc, ← lintegral_const_mul _
    (hG.lintegral_prod_right' (ν := ν))]
  calc
    _ = K l (e.1, Y) * ∫⁻ ω, ∫⁻ Z, H Z ω ∂volume ∂μ := by
      congr 1
      apply lintegral_congr
      intro ω
      simpa only [H, G, ν, P] using
        (freePinnedPathLaw_subperiodCut b hm hr (Y, e.2) (f := fun p ↦ f (Y, (ω, p)))
          (hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
    _ = K l (e.1, Y) * ∫⁻ Z, ∫⁻ ω, H Z ω ∂μ := by
      rw [lintegral_lintegral_swap (f := fun ω Z ↦ H Z ω) ((hH.comp measurable_swap).aemeasurable)]
    _ = _ := by
      have hOuter : Measurable (fun Z ↦ ∫⁻ ω, H Z ω ∂μ) := hH.lintegral_prod_right'
      rw [← lintegral_const_mul _ hOuter]
      apply lintegral_congr
      intro Z
      have hF : Measurable (fun p : Path × (Path × Path) ↦ f (Y, (p.1, (Z, p.2)))) :=
        hf.comp (measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      have : IsProbabilityMeasure (P m (Y, Z)) := isProbabilityMeasure_freePinnedPathLaw b hm (Y, Z)
      have : IsProbabilityMeasure (P r (Z, e.2)) := isProbabilityMeasure_freePinnedPathLaw b hr (Z, e.2)
      rw [lintegral_prod _ hF.aemeasurable, mul_assoc, ← lintegral_const_mul _ hF.lintegral_prod_right']

end
end BoseEinstein
