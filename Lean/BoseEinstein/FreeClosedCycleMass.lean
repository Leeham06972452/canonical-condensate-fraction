import BoseEinstein.FreeOpenCycleMeasure
import BoseEinstein.LongProbeReroot
import BoseEinstein.LocalStateTranslation

/-! # The free closed cycle mass with all torus windings -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Closing the open free cycle at its root gives the diagonal heat
kernel at the full cycle duration, times one torus volume. -/
theorem freePermutationLoopMeasure_finRotate_univ (b : Box) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    freePermutationLoopMeasure (b.withParticles (n + 1)) t (finRotate (n + 1)) univ =
      ENNReal.ofReal b.volume * freeTorusHeatKernel b.side ((n + 1 : ℕ) * (2 * t)) 0 0 := by
  let B := b.withParticles (n + 1)
  let T := Torus b.side
  let ν := (volume : Measure T)
  let νn := Measure.pi (fun _ : Fin n ↦ ν)
  let νB := (volume : Measure (Configuration B))
  let W := freeOpenCycleWeight b.side t n
  let Q (p : LabelledEndpoints B) := ∏ i, freeTorusHeatKernel b.side t (p.1 i) (p.2 i) *
    freeTorusHeatKernel b.side t (p.1 i) (p.2 (finRotate (n + 1) i))
  let _ := sfinite_loopPathReference B
  have hInner (p : LabelledEndpoints B) :
      (∫⁻ r : LoopBranch B × LoopBranch B, freeLoopSampleWeight B t (finRotate (n + 1)) (p, r)
          ∂(loopBranchReference B).prod (loopBranchReference B)) = Q p := by
    let q := (p.1, relabelConfiguration B (finRotate (n + 1)) p.2)
    change (∫⁻ r : LoopBranch B × LoopBranch B, freeLoopBranchWeight B t p r.1 *
      freeLoopBranchWeight B t q r.2 ∂(loopBranchReference B).prod (loopBranchReference B)) = Q p
    rw [lintegral_prod_mul (measurable_freeLoopBranchWeight_fixed B t p).aemeasurable
      (measurable_freeLoopBranchWeight_fixed B t q).aemeasurable, lintegral_freeLoopBranchWeight_eq_freeHeat,
      lintegral_freeLoopBranchWeight_eq_freeHeat, ← Finset.prod_mul_distrib]
    simp only [Q, q, relabelConfiguration_apply, B, Box.withParticles]
  have hQ : Measurable Q := by
    rw [← show _ = Q from funext hInner]
    exact (measurable_freeLoopSampleWeight B t (finRotate (n + 1))).lintegral_prod_right'
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ T) 0
  have hE : MeasurePreserving E.symm (ν.prod νn) νB :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).symm E
  have hES (p : T × (Fin n → T)) : E.symm p = Fin.cons (α := fun _ ↦ T) p.1 p.2 := by
    simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]
  calc
    _ = ∫⁻ p : LabelledEndpoints B, Q p ∂EndpointVolume B := by
      rw [freePermutationLoopMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_prod _ (measurable_freeLoopSampleWeight B t _).aemeasurable]
      exact lintegral_congr hInner
    _ = ∫⁻ M, ∫⁻ X, Q (M, X) ∂νB ∂νB := lintegral_prod _ hQ.aemeasurable
    _ = ∫⁻ X, ∫⁻ M, Q (M, X) ∂νB ∂νB := lintegral_lintegral_swap hQ.aemeasurable
    _ = ∫⁻ p : T × (Fin n → T), ∫⁻ M, Q (M, E.symm p) ∂νB ∂ν.prod νn :=
      (hE.lintegral_comp hQ.lintegral_prod_left').symm
    _ = ∫⁻ x, ∫⁻ Y, ∫⁻ M, Q (M, E.symm (x, Y)) ∂νB ∂νn ∂ν :=
      lintegral_prod _ (hQ.lintegral_prod_left'.comp E.symm.measurable).aemeasurable
    _ = ∫⁻ x, ∫⁻ M, ∫⁻ Y, W M Y x x ∂νn ∂νB ∂ν := by
      apply lintegral_congr
      intro x
      let G (p : (Fin n → T) × Configuration B) : LabelledEndpoints B := (p.2, E.symm (x, p.1))
      have hG : Measurable G := measurable_snd.prodMk
        (E.symm.measurable.comp (measurable_const.prodMk measurable_fst))
      calc
        _ = ∫⁻ M, ∫⁻ Y, Q (M, E.symm (x, Y)) ∂νn ∂νB := lintegral_lintegral_swap
          (hQ.comp hG).aemeasurable
        _ = _ := by simp only [hES]; rfl
    _ = _ := by
      have hDiag (x : T) : (∫⁻ M, ∫⁻ Y, W M Y x x ∂νn ∂νB) =
          freeTorusHeatKernel b.side ((n + 1 : ℕ) * (2 * t)) 0 0 := by
        calc
          _ = freeTorusHeatKernel b.side ((n + 1 : ℕ) * (2 * t)) x x :=
            lintegral_freeOpenCycle_atEndpoints b.side ht n x x
          _ = _ := by simp only [freeTorusHeatKernel, sub_self]
      have hVolume : ν univ = ENNReal.ofReal b.volume := localState_torusVolume b.side
      rw [show (∫⁻ x, ∫⁻ M, ∫⁻ Y, W M Y x x ∂νn ∂νB ∂ν) =
          ∫⁻ _x : T, freeTorusHeatKernel b.side ((n + 1 : ℕ) * (2 * t)) 0 0 ∂ν from lintegral_congr hDiag,
        lintegral_const, hVolume, mul_comm]

end
end BoseEinstein
