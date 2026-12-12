import BoseEinstein.CanonicalLoopLaw
import BoseEinstein.OpenRootCoordinates

/-!
# Splitting the closed-loop reference variables

The Lebesgue variables at both cuts, the integer windings, and the pinned
bridge noises split into independent products over the bath and the cycle.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

def interleaveProducts {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)
  measurable_invFun := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)

theorem measurePreserving_interleaveProducts {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD] :
    MeasurePreserving interleaveProducts ((μA.prod μB).prod (μC.prod μD))
      ((μA.prod μC).prod (μB.prod μD)) := by
  let e₁ : (A × B) × (C × D) ≃ᵐ A × (B × (C × D)) := MeasurableEquiv.prodAssoc
  let e₂ : B × (C × D) ≃ᵐ (B × C) × D := MeasurableEquiv.prodAssoc.symm
  let e₃ : B × C ≃ᵐ C × B := MeasurableEquiv.prodComm
  let e₄ : (C × B) × D ≃ᵐ C × (B × D) := MeasurableEquiv.prodAssoc
  let e₅ : A × (C × (B × D)) ≃ᵐ (A × C) × (B × D) := MeasurableEquiv.prodAssoc.symm
  have h₁ : MeasurePreserving e₁ ((μA.prod μB).prod (μC.prod μD)) (μA.prod (μB.prod (μC.prod μD))) :=
    measurePreserving_prodAssoc μA μB _
  have h₂ : MeasurePreserving e₂ (μB.prod (μC.prod μD)) ((μB.prod μC).prod μD) :=
    (measurePreserving_prodAssoc μB μC μD).symm MeasurableEquiv.prodAssoc
  have h₃ : MeasurePreserving e₃ (μB.prod μC) (μC.prod μB) := Measure.measurePreserving_swap
  have h₄ : MeasurePreserving e₄ ((μC.prod μB).prod μD) (μC.prod (μB.prod μD)) :=
    measurePreserving_prodAssoc μC μB μD
  have h₅ : MeasurePreserving e₅ (μA.prod (μC.prod (μB.prod μD))) ((μA.prod μC).prod (μB.prod μD)) :=
    (measurePreserving_prodAssoc μA μC _).symm MeasurableEquiv.prodAssoc
  exact h₅.comp (((MeasurePreserving.id μA).prod (h₄.comp
    ((h₃.prod (MeasurePreserving.id μD)).comp h₂))).comp h₁)

private theorem measurePreserving_count_split {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] [MeasurableSingletonClass C]
    [Countable B] [Countable C] [SigmaFinite (Measure.count : Measure C)]
    (e : A ≃ᵐ B × C) :
    MeasurePreserving e Measure.count (Measure.count.prod Measure.count) := by
  refine ⟨e.measurable, Measure.ext_of_singleton ?_⟩
  intro p
  rw [Measure.map_apply e.measurable (measurableSet_singleton p)]
  have h : e ⁻¹' {p} = {e.symm p} := by
    ext x
    exact e.toEquiv.eq_symm_apply.symm
  rw [h, show ({p} : Set (B × C)) = {p.1} ×ˢ {p.2} from (singleton_prod_singleton ..).symm,
    Measure.prod_prod, Measure.count_singleton, Measure.count_singleton, Measure.count_singleton, mul_one]

/-- Separate the winding integers and bridge noise by the same partition of labels. -/
def splitLoopBranch (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles) :
    LoopBranch b ≃ᵐ LoopBranch (b.withParticles m) × LoopBranch (b.withParticles k) :=
  ((splitPi (A := ℤ) (directionPartition e)).prodCongr
    (splitPi (A := C(Time, ℝ)) (directionPartition e))).trans interleaveProducts

theorem measurePreserving_splitLoopBranch (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles) :
    MeasurePreserving (splitLoopBranch b e) (loopBranchReference b)
      ((loopBranchReference (b.withParticles m)).prod (loopBranchReference (b.withParticles k))) := by
  let E := splitPi (A := ℤ) (directionPartition e)
  have hE : MeasurePreserving E Measure.count (Measure.count.prod Measure.count) :=
    measurePreserving_count_split E
  have hβ : MeasurePreserving (splitPi (A := C(Time, ℝ)) (directionPartition e))
      (coordinateBridge b.particles) ((coordinateBridge m).prod (coordinateBridge k)) :=
    measurePreserving_splitPi bridgeLaw (directionPartition e)
  exact (measurePreserving_interleaveProducts Measure.count Measure.count
    (coordinateBridge m) (coordinateBridge k)).comp (hE.prod hβ)

/-- The endpoint volume splits jointly at the two cuts. -/
def splitLoopEndpoints (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles) :
    LabelledEndpoints b ≃ᵐ LabelledEndpoints (b.withParticles m) × LabelledEndpoints (b.withParticles k) :=
  ((splitCycleConfiguration b e).prodCongr (splitCycleConfiguration b e)).trans interleaveProducts

theorem measurePreserving_splitLoopEndpoints (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) :
    MeasurePreserving (splitLoopEndpoints b e) (EndpointVolume b)
      ((EndpointVolume (b.withParticles m)).prod (EndpointVolume (b.withParticles k))) := by
  let μ := (volume : Measure (Configuration (b.withParticles m)))
  let ν := (volume : Measure (Configuration (b.withParticles k)))
  have h := measurePreserving_splitCycleConfiguration b e
  exact (measurePreserving_interleaveProducts μ ν μ ν).comp (h.prod h)

abbrev loopPathReference (b : Box) : Measure (LoopPathSample b) :=
  (EndpointVolume b).prod ((loopBranchReference b).prod (loopBranchReference b))

/-- Complete separation of the reference variables of a closed-loop sample. -/
def splitLoopPathSample (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles) :
    LoopPathSample b ≃ᵐ LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles k) :=
  let E := splitLoopEndpoints b e
  let F := splitLoopBranch b e
  E.prodCongr (((F.prodCongr F).trans interleaveProducts)) |>.trans interleaveProducts

theorem measurePreserving_splitLoopPathSample (b : Box) {m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin b.particles) :
    MeasurePreserving (splitLoopPathSample b e) (loopPathReference b)
      ((loopPathReference (b.withParticles m)).prod (loopPathReference (b.withParticles k))) := by
  let μ := loopBranchReference (b.withParticles m)
  let ν := loopBranchReference (b.withParticles k)
  have h := measurePreserving_splitLoopBranch b e
  have hB := (measurePreserving_interleaveProducts μ ν μ ν).comp (h.prod h)
  have hE := measurePreserving_splitLoopEndpoints b e
  exact (measurePreserving_interleaveProducts (EndpointVolume (b.withParticles m))
    (EndpointVolume (b.withParticles k)) (μ.prod μ) (ν.prod ν)).comp (hE.prod hB)

@[simp] theorem splitLoopEndpoints_fst (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (p : LabelledEndpoints b) :
    (splitLoopEndpoints b e p).1 = restrictEndpoints b (fun i ↦ e (.inl i)) p :=
  Prod.ext (splitCycleConfiguration_fst b e p.1) (splitCycleConfiguration_fst b e p.2)

@[simp] theorem splitLoopEndpoints_snd (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (p : LabelledEndpoints b) :
    (splitLoopEndpoints b e p).2 = restrictEndpoints b (fun j ↦ e (.inr j)) p :=
  Prod.ext (splitCycleConfiguration_snd b e p.1) (splitCycleConfiguration_snd b e p.2)

@[simp] theorem splitLoopBranch_fst (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (p : LoopBranch b) :
    (splitLoopBranch b e p).1 =
      (fun i ↦ p.1 (e (.inl i.1), i.2), fun i ↦ p.2 (e (.inl i.1), i.2)) :=
  Prod.ext (splitPi_direction_fst e p.1) (splitPi_direction_fst e p.2)

@[simp] theorem splitLoopBranch_snd (b : Box) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (p : LoopBranch b) :
    (splitLoopBranch b e p).2 =
      (fun j ↦ p.1 (e (.inr j.1), j.2), fun j ↦ p.2 (e (.inr j.1), j.2)) :=
  Prod.ext (splitPi_direction_snd e p.1) (splitPi_direction_snd e p.2)

end
end BoseEinstein
