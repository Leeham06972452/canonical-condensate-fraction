import BoseEinstein.HardSphereVacancyInsertion
import BoseEinstein.HalfPeriodBranchMarginal

/-!
# Translation invariance of the confined singleton weight
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal

noncomputable section

private def translateSingletonLoop (b : Box) (z : Torus b.side)
    (p : LoopPathSample (b.withParticles 1)) : LoopPathSample (b.withParticles 1) :=
  let a : Configuration (b.withParticles 1) := fun _ ↦ z
  ((p.1.1 + a, p.1.2 + a), p.2)

private theorem windingDisplacement_translate (b : Box) (a : Configuration b)
    (p : LabelledEndpoints b) (n : Direction b → ℤ) :
    windingDisplacement b (p.1 + a, p.2 + a) n = windingDisplacement b p n := by
  unfold windingDisplacement
  rw [show p.2 + a - (p.1 + a) = p.2 - p.1 by abel]

private theorem loopBranchPath_translate_at (b : Box) (a : Configuration b) (t : ℝ)
    (p : LabelledEndpoints b) (q : LoopBranch b) (u : Time) (i : Fin b.particles) (j : Fin 3) :
    loopBranchPath b t (p.1 + a, p.2 + a) q u i j =
      loopBranchPath b t p q u i j + a i j := by
  simp only [loopBranchPath, bridgeTrajectory, windingDisplacement_translate, displaceConfiguration,
    ContinuousMap.coe_mk, Pi.add_apply]
  ac_rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
private theorem translateSingletonLoop_preserving (b : Box) (t : ℝ) (z : Torus b.side) :
    MeasurePreserving (translateSingletonLoop b z) (freeSingletonLoopMeasure b t) (freeSingletonLoopMeasure b t) := by
  let B := b.withParticles 1
  let L := b.side
  let a : Configuration B := fun _ ↦ z
  let E := translateSingletonLoop b z
  let _ : ∀ _ : Fin 3, (volume : Measure (AddCircle L.val)).IsAddHaarMeasure :=
    fun _ ↦ circleVolume_isAddHaarMeasure L
  let _ : (volume : Measure (Torus L)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 ↦ (volume : Measure (AddCircle L.val)))
  let _ : (volume : Measure (Configuration B)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 1 ↦ (volume : Measure (Torus L)))
  let _ : (volume : Measure (Configuration B)).IsAddRightInvariant :=
    IsAddLeftInvariant.isAddRightInvariant
  let _ := sfinite_loopPathReference B
  have hT := measurePreserving_add_right (volume : Measure (Configuration B)) a
  have hR : MeasurePreserving E (loopPathReference B) (loopPathReference B) :=
    (hT.prod hT).prod (MeasurePreserving.id ((loopBranchReference B).prod (loopBranchReference B)))
  let W := freeLoopSampleWeight B t (1 : Equiv.Perm (Fin B.particles))
  have hw : W ∘ E = W := by
    funext p
    have hId (q : Configuration B) : relabelConfiguration B (1 : Equiv.Perm (Fin B.particles)) q = q := by
      funext i j
      rfl
    change freeLoopBranchWeight B t (p.1.1 + a, p.1.2 + a) p.2.1 *
        freeLoopBranchWeight B t (p.1.1 + a, relabelConfiguration B 1 (p.1.2 + a)) p.2.2 =
      freeLoopBranchWeight B t p.1 p.2.1 *
        freeLoopBranchWeight B t (p.1.1, relabelConfiguration B 1 p.1.2) p.2.2
    rw [hId, hId]
    simp only [freeLoopBranchWeight, windingDisplacement_translate]
    rfl
  refine ⟨hR.measurable, ?_⟩
  have he := map_withDensity_comp_of_preserving hR
    (measurable_freeLoopSampleWeight B t (1 : Equiv.Perm (Fin B.particles)))
  change ((loopPathReference B).withDensity (W ∘ E)).map E = (loopPathReference B).withDensity W at he
  rw [hw] at he
  exact he

private theorem mem_confinedSingletonEvent_at (b : Box) (t r : ℝ) (z : Torus b.side)
    (p : LoopPathSample (b.withParticles 1)) :
    p ∈ confinedSingletonEvent b t r z ↔
      ∀ u : Time, torusDistance b.side ((singletonInsertedBranches b t p).1 u 0) z < r ∧
        torusDistance b.side ((singletonInsertedBranches b t p).2 u 0) z < r := by
  constructor
  · intro h u
    exact ⟨h.1 (mem_range_self u) 0, h.2 (mem_range_self u) 0⟩
  · intro h
    constructor
    · rintro _ ⟨u, rfl⟩ i
      change torusDistance b.side ((singletonInsertedBranches b t p).1 u i) z < r
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact (h u).1
    · rintro _ ⟨u, rfl⟩ i
      change torusDistance b.side ((singletonInsertedBranches b t p).2 u i) z < r
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact (h u).2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- The free confined singleton has the same weight at any center in the torus. -/
theorem freeSingletonLoopMeasure_confined_eq_zero_center (b : Box) (t r : ℝ) (z : Torus b.side) :
    freeSingletonLoopMeasure b t (confinedSingletonEvent b t r z) =
      freeSingletonLoopMeasure b t (confinedSingletonEvent b t r 0) := by
  let B := b.withParticles 1
  let E := translateSingletonLoop b z
  let hE := translateSingletonLoop_preserving b t z
  have hD (x : Torus b.side) : torusDistance b.side (x + z) z = torusDistance b.side x 0 := by
    calc
      _ = torusDistance b.side (x + z) (0 + z) := by rw [zero_add]
      _ = _ := by simp only [torusDistance, Pi.add_apply, dist_add_right]
  have hPre : E ⁻¹' confinedSingletonEvent b t r z = confinedSingletonEvent b t r 0 := by
    ext p
    rw [mem_preimage, mem_confinedSingletonEvent_at, mem_confinedSingletonEvent_at]
    have h₁ (u : Time) : (singletonInsertedBranches b t (E p)).1 u 0 =
        (singletonInsertedBranches b t p).1 u 0 + z := by
      funext j
      exact loopBranchPath_translate_at B (fun _ ↦ z) t p.1 p.2.1 u 0 j
    have h₂ (u : Time) : (singletonInsertedBranches b t (E p)).2 u 0 =
        (singletonInsertedBranches b t p).2 u 0 + z := by
      funext j
      exact loopBranchPath_translate_at B (fun _ ↦ z) t p.1 p.2.2 u 0 j
    simp_rw [h₁, h₂, hD]
  change freeSingletonLoopMeasure b t (confinedSingletonEvent b t r z) = _
  rw [← hE.map_eq, Measure.map_apply hE.measurable (measurableSet_confinedSingletonEvent b t r z)]
  change freeSingletonLoopMeasure b t (E ⁻¹' confinedSingletonEvent b t r z) = _
  rw [hPre, hE.map_eq]

end
end BoseEinstein
