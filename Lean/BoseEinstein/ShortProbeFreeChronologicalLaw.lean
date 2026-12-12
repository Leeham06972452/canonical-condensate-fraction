import BoseEinstein.OpenArmWholePeriodElementaryLaw
import BoseEinstein.ShortCycleOccupationIntegral

/-! The chronological elementary path law of an actual free canonical permutation sector. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private theorem measurable_freeLoopBranchWeight_at (b : Box) (t : ℝ) (e : LabelledEndpoints b) :
    Measurable (freeLoopBranchWeight b t e) :=
  (measurable_of_countable (fun n ↦ displacementPDF b t (windingDisplacement b e n))).comp measurable_fst

private theorem map_freeLoopBranchMeasure (b : Box) (d : {t : ℝ // 0 < t}) (e : LabelledEndpoints b) :
    ((loopBranchReference b).withDensity (freeLoopBranchWeight b d.val e)).map (loopBranchPath b d.val e) =
      wholePeriodElementaryPinnedMeasure b d e := by
  have hK := freeEndpointKernel_pos_ne_top b d.property e
  unfold wholePeriodElementaryPinnedMeasure freePinnedPathLaw
  rw [smul_smul, ENNReal.mul_inv_cancel hK.1.ne' hK.2, one_smul]

set_option maxHeartbeats 1000000 in
/-- The free branch model retains all torus windings and has exactly the
product of the heat-scaled one-particle pinned paths, in chronological slots. -/
theorem lintegral_freePermutationLoopMeasure_chronologicalPaths (b : Box) (d : {t : ℝ // 0 < t})
    (σ : Equiv.Perm (Fin b.particles))
    {f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f (fixedTwoCutChronologicalPaths b d 1 σ p) ∂freePermutationLoopMeasure b d.val σ) =
      ∫⁻ e : LabelledEndpoints b, ∫⁻ a, f (e, a) ∂Measure.pi
        (fun s ↦ wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d (wholePeriodSlotEndpoints b 1 σ e s))
        ∂EndpointVolume b := by
  let R := loopBranchReference b
  let C := openArmSingletonChainCut b d []
  let T := wholePeriodChronologicalPaths b
  let G := fun p ↦ f (fixedTwoCutChronologicalPaths b d 1 σ p)
  have hG : Measurable G := hf.comp (measurable_fixedTwoCutChronologicalPaths b d 1 σ)
  have hC : Measurable C := measurable_openArmSingletonChainCut b d []
  have hT : Measurable T := measurable_wholePeriodChronologicalPaths b
  have hD := measurable_freeLoopSampleWeight b d.val σ
  change (∫⁻ p, G p ∂((EndpointVolume b).prod (R.prod R)).withDensity (freeLoopSampleWeight b d.val σ)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hG, lintegral_prod _ (hD.mul hG).aemeasurable]
  apply lintegral_congr
  intro e
  let e' := (e.1, relabelConfiguration b σ e.2)
  let H₁ := freeLoopBranchWeight b d.val e
  let H₂ := freeLoopBranchWeight b d.val e'
  let A := Prod.map (loopBranchPath b d.val e) (loopBranchPath b d.val e')
  let pay (a : WholePeriodPathArray b) := f (e, a)
  let g (a : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) :=
    pay (T (C a.1, C a.2))
  let μ := wholePeriodElementaryPinnedMeasure b d e
  let ν := wholePeriodElementaryPinnedMeasure b d e'
  have hA : Measurable A := (measurable_loopBranchPath_fixedEndpoints b d.val e).prodMap
    (measurable_loopBranchPath_fixedEndpoints b d.val e')
  have hPay : Measurable pay := hf.comp measurable_prodMk_left
  have hg : Measurable g := hPay.comp (hT.comp (hC.prodMap hC))
  have hGA : Measurable (fun a : LoopBranch b × LoopBranch b ↦ g (A a)) := hg.comp hA
  have hPT : Measurable (fun a : OpenArmSingletonChainArray b 0 × OpenArmSingletonChainArray b 0 ↦
      pay (T a)) := hPay.comp hT
  have hH₁ : Measurable H₁ := measurable_freeLoopBranchWeight_at b d.val e
  have hH₂ : Measurable H₂ := measurable_freeLoopBranchWeight_at b d.val e'
  have hH : Measurable (fun a : LoopBranch b × LoopBranch b ↦ H₁ a.1 * H₂ a.2) :=
    (hH₁.comp measurable_fst).mul (hH₂.comp measurable_snd)
  have hObs (p : LoopBranch b × LoopBranch b) : G (e, p) = g (A p) := by
    unfold G fixedTwoCutChronologicalPaths fixedTwoCutChainArrays
    rw [fixedTwoCutBranchPaths_eq]
    rfl
  have hμ : μ.map C = openArmBranchChainArrayMeasure b d [] e := map_openArmSingletonChains b d [] e
  have hν : ν.map C = openArmBranchChainArrayMeasure b d [] e' := map_openArmSingletonChains b d [] e'
  have hThird : ((μ.map C).prod (ν.map C)).map T = Measure.pi
      (fun s ↦ wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ d (wholePeriodSlotEndpoints b 1 σ e s)) := by
    rw [hμ, hν]
    exact map_wholePeriodChronologicalPaths b d 1 σ e
  calc
    _ = ∫⁻ p, (H₁ p.1 * H₂ p.2) * g (A p) ∂(R.prod R) := by
      exact lintegral_congr (fun p ↦ congrArg (fun z ↦ H₁ p.1 * H₂ p.2 * z) (hObs p))
    _ = ∫⁻ p, g (A p) ∂(R.withDensity H₁).prod (R.withDensity H₂) := by
      rw [prod_withDensity hH₁ hH₂, lintegral_withDensity_eq_lintegral_mul _ hH hGA]
      rfl
    _ = ∫⁻ p, g p ∂(μ.prod ν) := by
      rw [← lintegral_map hg hA]
      unfold A
      rw [← Measure.map_prod_map _ _ (measurable_loopBranchPath_fixedEndpoints b d.val e)
        (measurable_loopBranchPath_fixedEndpoints b d.val e'), map_freeLoopBranchMeasure, map_freeLoopBranchMeasure]
    _ = ∫⁻ p, pay (T p) ∂(μ.map C).prod (ν.map C) := by
      rw [Measure.map_prod_map _ _ hC hC]
      exact (lintegral_map hPT (hC.prodMap hC)).symm
    _ = ∫⁻ a, pay a ∂((μ.map C).prod (ν.map C)).map T := (lintegral_map hPay hT).symm
    _ = _ := by rw [hThird]

/-- At a canonical half-branch phase, the same point is read directly from
its chronological singleton slot. The first branch reverses its parameter. -/
theorem fixedTwoCutChronologicalPaths_one_apply (b : Box) (d : {t : ℝ // 0 < t})
    (σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) (i : Fin b.particles) (s : Time)
    (side : Bool) :
    (fixedTwoCutChronologicalPaths b d 1 σ p).2 (side, i) (if side then reverseTime s else s) 0 =
      (if side then firstOccupationBranch b d.val p else secondOccupationBranch b d.val σ p) s i := by
  unfold fixedTwoCutChronologicalPaths fixedTwoCutChainArrays
  rw [fixedTwoCutBranchPaths_eq]
  cases side
  · rfl
  · change loopBranchPath b d.val (p.1.1, relabelConfiguration b 1 p.1.2) p.2.1
      (reverseTime (reverseTime s)) i = firstOccupationBranch b d.val p s i
    rw [show reverseTime (reverseTime s) = s from unitInterval.symm_symm s]
    rfl

end
end BoseEinstein
