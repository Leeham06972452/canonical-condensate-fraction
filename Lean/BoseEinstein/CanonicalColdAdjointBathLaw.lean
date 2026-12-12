import BoseEinstein.CanonicalColdAdjointBathComponents
import BoseEinstein.CanonicalColdGramComponentMarginal

/-! # The independent component law of both physical bath endpoint arrays -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set OAI.HardSphere
open scoped ENNReal

noncomputable section

namespace PartialMatching

variable {ι : Type*} (M : PartialMatching ι) [Finite ι] {X : Type*}

/-- Observe the two exterior endpoints on an open component. On a
closed component the fixed observation retains only its total mass. -/
def gramBathObserve (d : X × X) (c : M.Components) (z : M.ComponentVertices c → X) : X × X := by
  classical
  exact if h : ∃ x, M.componentOf x = c ∧ M.next x = none then
    (z (M.openComponentFirst ⟨c, h⟩), z (M.openComponentLast ⟨c, h⟩)) else d

theorem measurable_gramBathObserve [MeasurableSpace X] (d : X × X) (c : M.Components) :
    Measurable (M.gramBathObserve d c) := by
  classical
  unfold gramBathObserve
  split
  · exact (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  · exact measurable_const

theorem gramBathObserve_open (d : X × X) (c : M.OpenComponents) (z : M.ComponentVertices c.val → X) :
    M.gramBathObserve d c.val z = (z (M.openComponentFirst c), z (M.openComponentLast c)) := by
  classical
  unfold gramBathObserve
  rw [dite_eq_left c.property]
  rfl

end PartialMatching

set_option maxHeartbeats 2400000 in
/-- Each physical Gram-embedding test equals a joint integral over the
independent graph-component endpoint marginals. The two bath tests read
opposite endpoints of exactly the same open components. -/
theorem lintegral_coldAdjointEmbeddingBath_eq_componentObservations
    (b : Box) (m k : ℕ) (e : Fin k ↪ Fin (m + k))
    {U : Torus b.side × Torus b.side → ℝ≥0∞} (hU : Measurable U)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hUC : ∀ x, U x ≤ C)
    (F : Configuration (b.withParticles m) → ℂ) (hF : Measurable F)
    (hSym : ∀ τ Y, F (relabelConfiguration (b.withParticles m) τ Y) = F Y) :
    let B := b.withParticles (m + k)
    let M := coldAdjointEmbeddingMatching m k e
    let L := coldAdjointLeftBathComponents m k e
    let W (p : M.Components → Torus b.side × Torus b.side) :=
      ENNReal.ofReal (‖F (fun j ↦ (p (L j).val).2)‖ * ‖F (fun j ↦ (p (L j).val).1)‖)
    (∫⁻ X : Configuration B,
        (∏ i : Fin k, U (X (Fin.natAdd m i), X (e i))) *
          ENNReal.ofReal (‖F (splitConfiguration m k b.side X).1‖ *
            ‖F (splitConfiguration m k b.side
              (relabelConfiguration B (coldMarkedEmbeddingCompletion m k e) X)).1‖)) =
      (by
        classical
        letI := Fintype.ofFinite M.Components
        exact ∫⁻ p, W p ∂Measure.pi (fun c : M.Components ↦
          ((Measure.pi (fun _ : M.ComponentVertices c ↦ (volume : Measure (Torus b.side)))).withDensity
            (M.componentGramWeight c U)).map (M.gramBathObserve (0, 0) c))) := by
  classical
  intro B M L W
  let := Fintype.ofFinite M.Components
  let T := Torus b.side
  let μ := (volume : Measure T)
  let ν := (volume : Measure (Configuration B))
  let G (x : Configuration B) := ∏ i, M.gramEdge U x i
  let E := M.componentAssemble (X := T)
  let A (x : Configuration B) (c : M.Components) := M.gramBathObserve (0, 0) c (E.symm x c)
  have hA : Measurable A := Measurable.of_eval fun c ↦
    (M.measurable_gramBathObserve (0, 0) c).comp ((measurable_pi_apply c).comp E.symm.measurable)
  have hL (c : M.OpenComponents) (x : Configuration B) :
      A x c.val = (x (M.openComponentFirst c).val, x (M.openComponentLast c).val) := by
    dsimp only [A]
    rw [M.gramBathObserve_open]
    have hObs (i : M.ComponentVertices c.val) : E.symm x c.val i = x i.val := by
      rw [← M.componentAssemble_apply (E.symm x) c.val i]
      exact congrArg (fun y : Configuration B ↦ y i.val) (E.apply_symm_apply x)
    rw [hObs, hObs]
  have hW : Measurable W := by
    have hPick (j : Fin m) : Measurable (fun p : M.Components → T × T ↦ p (L j).val) :=
      measurable_pi_apply (L j).val
    have h₁ : Measurable (fun p : M.Components → T × T ↦ (fun j : Fin m ↦ (p (L j).val).2)) :=
      Measurable.of_eval (fun j ↦ (hPick j).snd)
    have h₂ : Measurable (fun p : M.Components → T × T ↦ (fun j : Fin m ↦ (p (L j).val).1)) :=
      Measurable.of_eval (fun j ↦ (hPick j).fst)
    exact ((hF.comp h₁).norm.mul ((hF.comp h₂).norm)).ennreal_ofReal
  have hEq (x : Configuration B) : W (A x) =
      ENNReal.ofReal (‖F (splitConfiguration m k b.side x).1‖ *
        ‖F (splitConfiguration m k b.side (relabelConfiguration B (coldMarkedEmbeddingCompletion m k e) x)).1‖) := by
    obtain ⟨h₁, h₂⟩ := coldAdjointBathWaves_eq_openComponentObservations b m k e F hSym x
    change ENNReal.ofReal (‖F (fun j ↦ (A x (L j).val).2)‖ * ‖F (fun j ↦ (A x (L j).val).1)‖) = _
    simp_rw [hL]
    rw [h₁, h₂]
  have hG : Measurable G := by
    have hGram := coldAdjointEmbedding_prod_gramEdge m k e U
    have hG' : G = (fun x : Configuration B ↦ ∏ i : Fin k, U (x (Fin.natAdd m i), x (e i))) := funext hGram
    rw [hG']
    exact Finset.measurable_fun_prod _ fun i _ ↦ hU.comp
      ((measurable_pi_apply (Fin.natAdd m i)).prodMk (measurable_pi_apply (e i)))
  calc
    _ = ∫⁻ x : Configuration B, G x * W (A x) ∂ν := by
      apply lintegral_congr
      intro x
      rw [hEq]
      exact congrArg (· * _) (coldAdjointEmbedding_prod_gramEdge m k e U x).symm
    _ = ∫⁻ p, W p ∂(ν.withDensity G).map A := by
      rw [lintegral_map hW hA]
      exact (lintegral_withDensity_eq_lintegral_mul ν hG (hW.comp hA)).symm
    _ = _ := by
      have hLaw := M.map_gramLaw_componentObservations μ hU hC hUC
        (fun c ↦ M.gramBathObserve (0, 0) c) (fun c ↦ M.measurable_gramBathObserve (0, 0) c)
      rw [show (ν.withDensity G).map A = _ from hLaw]

end
end BoseEinstein.MarkedSegment
