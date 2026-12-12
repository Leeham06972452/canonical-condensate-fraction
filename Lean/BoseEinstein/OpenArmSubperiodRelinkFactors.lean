import BoseEinstein.OpenArmSubperiodRelinkInteraction
import BoseEinstein.OpenArmSplitSubperiodArmProduct
import BoseEinstein.OpenArmSplitSubperiodRecordDensity

/-! # Relinking preserves the frozen and individual interaction factors -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener
open Classical
open scoped ENNReal

noncomputable section

variable {b : Box}
variable (τ σ τ' σ' : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
variable (hFrozen : ∀ d i, i ∈ F →
  (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i)

private abbrev FactorClass (F : Finset (Fin b.particles)) :=
  Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F))

private def relinkFactorClass (E : RemainingArm F ≃ RemainingArm F) : FactorClass F → FactorClass F :=
  Sum.map id (Sum.map E (Sym2.map E))

private def unaryFactorClass : Unit ⊕ RemainingArm F → FactorClass F :=
  Sum.map id Sum.inl

private theorem relinkFactorClass_owner (dec : DecidableEq (RemainingArm F)) (E : RemainingArm F ≃ RemainingArm F)
    (u v : Option (RemainingArm F)) :
    @openArmCutComparisonOwner _ dec (u.map E) (v.map E) =
      relinkFactorClass F E (@openArmCutComparisonOwner _ dec u v) := by
  cases u with
  | none => cases v <;> rfl
  | some i =>
    cases v with
    | none => rfl
    | some j =>
      by_cases h : i = j
      · subst j
        simp [openArmCutComparisonOwner, relinkFactorClass]
      · simp [openArmCutComparisonOwner, relinkFactorClass, h, E.injective.ne h]

private theorem relinkFactorClass_eq_unary_iff (E : RemainingArm F ≃ RemainingArm F)
    (k : Unit ⊕ RemainingArm F) (a : FactorClass F) :
    relinkFactorClass F E a = unaryFactorClass F (Sum.map id E k) ↔ a = unaryFactorClass F k := by
  rcases k with (_ | j) <;> rcases a with (_ | (_ | _)) <;>
    simp [relinkFactorClass, unaryFactorClass, E.injective.eq_iff]

variable {Ω : Type*} [MeasurableSpace Ω] (v : Interaction) (r : ℝ)

private def subperiodRelinkPieces (τ σ : Equiv.Perm (Fin b.particles)) (d : Fin 2) :
    PhysicalPieces (b := b) F (CanonicalSubperiodLift b) Ω (fun _ ↦ Unit) :=
  subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d)
    (fun _ _ a ↦ openArmPinnedSamplePath b.side r a.2)
    (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)

set_option maxHeartbeats 600000 in
private theorem subperiodRelinkPieces_factor (d : Fin 2) (k : Unit ⊕ RemainingArm F)
    (z : Ω × (FrozenArm F → CanonicalSubperiodLift b))
    (a : RemainingArm F → CanonicalSubperiodLift b) :
    let E := subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen
    (subperiodRelinkPieces F r τ' σ' d).factor subperiodArmInterval v r
        (unaryFactorClass F (Sum.map id E k)) z (a ∘ E.symm) =
      (subperiodRelinkPieces F r τ σ d).factor subperiodArmInterval v r (unaryFactorClass F k) z a := by
  classical
  intro E
  let p := subperiodRelinkPieces (Ω := Ω) F r τ σ d
  let q := subperiodRelinkPieces (Ω := Ω) F r τ' σ' d
  let A := subperiodCanonicalAssignment τ σ d
  let A' := subperiodCanonicalAssignment τ' σ' d
  have hLive (i : Fin b.particles) : A' i ∈ F ↔ A i ∈ F := by
    have h := subperiodRelinkArm_mem_frozen_iff τ σ τ' σ' F hFrozen (A i, d)
    rwa [subperiodRelinkArm_assignment] at h
  have hTag (i : Fin b.particles) (hi : A i ∈ F) : A' i = A i := by
    have he : A.symm (A i) = A'.symm (A i) := hFrozen d (A i) hi
    exact A'.symm.injective ((A'.symm_apply_apply i).trans ((A.symm_apply_apply i).symm.trans he))
  have hRemaining (i : Fin b.particles) (hi : A i ∉ F) :
      E (⟨(A i, d), hi⟩ : RemainingArm F) =
        ⟨(A' i, d), fun h ↦ hi ((hLive i).mp h)⟩ :=
    Subtype.ext (subperiodRelinkArm_assignment τ σ τ' σ' i d)
  have hOwner (i : Fin b.particles) (s : Unit) :
      q.owner i s = (p.owner i s).map E := by
    by_cases hi : A i ∈ F
    · simp [p, q, subperiodRelinkPieces, subperiodArmPieces, A, A', hi, (hLive i).mpr hi]
    · have hi' : A' i ∉ F := fun h ↦ hi ((hLive i).mp h)
      dsimp only [A, A'] at hi hi'
      simp only [p, q, subperiodRelinkPieces, subperiodArmPieces, hi, hi', dite_false,
        Option.map_some]
      exact congrArg some (hRemaining i hi).symm
  have hPath (i : Fin b.particles) (s : Unit) : q.path i s z (a ∘ E.symm) = p.path i s z a := by
    by_cases hi : A i ∈ F
    · have hi' := (hLive i).mpr hi
      dsimp only [A, A'] at hi hi'
      simp only [p, q, PhysicalPieces.path, subperiodRelinkPieces, subperiodArmPieces,
        hi, hi', dite_true]
      have hf : (⟨(A' i, d), hi'⟩ : FrozenArm F) = ⟨(A i, d), hi⟩ :=
        Subtype.ext (congrArg (fun j ↦ (j, d)) (hTag i hi))
      rw [hf]
    · have hi' : A' i ∉ F := fun h ↦ hi ((hLive i).mp h)
      dsimp only [A, A'] at hi hi'
      simp only [p, q, PhysicalPieces.path, subperiodRelinkPieces, subperiodArmPieces,
        hi, hi', dite_false, Sum.elim_inr, Function.comp_apply]
      rw [← hRemaining i hi, E.symm_apply_apply]
  change q.factor subperiodArmInterval v r _ z (a ∘ E.symm) = p.factor subperiodArmInterval v r _ z a
  unfold PhysicalPieces.factor
  apply Finset.prod_congr rfl
  intro e _
  have hOwner' : q.comparisonOwner e = relinkFactorClass F E (p.comparisonOwner e) := by
    unfold PhysicalPieces.comparisonOwner
    rw [hOwner, hOwner]
    exact relinkFactorClass_owner F _ E _ _
  have hClass : q.comparisonOwner e = unaryFactorClass F (Sum.map id E k) ↔
      p.comparisonOwner e = unaryFactorClass F k :=
    hOwner' ▸ (relinkFactorClass_eq_unary_iff F E k (p.comparisonOwner e))
  by_cases he : p.comparisonOwner e = unaryFactorClass F k
  · simp only [he, hClass.mpr he, ite_true, PhysicalPieces.comparison, hPath]
  · simp only [he, mt hClass.mp he, ite_false]

/-- Relinking the live arms leaves the physical interaction of the
frozen paths unchanged. -/
theorem canonicalSubperiodFrozenFactor_relink (d : Fin 2)
    (z : FrozenArm F → CanonicalSubperiodLift b) (a : RemainingArm F → CanonicalSubperiodLift b) :
    let E := subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen
    canonicalSubperiodLiftedFactor b v r τ' σ' F d (.inl ()) z (a ∘ E.symm) =
      canonicalSubperiodLiftedFactor b v r τ σ F d (.inl ()) z a :=
  subperiodRelinkPieces_factor τ σ τ' σ' F hFrozen v r d (.inl ()) ((), z) a

/-- A single live arm retains its entire interaction with the frozen bath
when it is relinked to another mark at the same original anchor and half. -/
theorem subperiodSplitArmWeight_relink (root : Fin b.particles)
    (z : SubperiodSplitFrozenArray b root F) (j : RemainingArm F) (a : SubperiodSplitArm b) :
    let E := subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen
    subperiodSplitArmWeight b root v (r := r) τ' σ' F (E j) (z, a) =
      subperiodSplitArmWeight b root v (r := r) τ σ F j (z, a) := by
  intro E
  exact congrArg₂ (· * ·)
    (subperiodRelinkPieces_factor τ σ τ' σ' F hFrozen v r 0 (.inr j) z (fun _ ↦ a))
    (subperiodRelinkPieces_factor τ σ τ' σ' F hFrozen v r 1 (.inr j) z (fun _ ↦ a))

include hFrozen in
/-- The exterior and frozen interaction density does not change when the
surviving arms are relinked while retaining the recorded anchors. -/
theorem subperiodSplitFrozenInteraction_relink (root : Fin b.particles) (l : ℝ)
    (fill : SubperiodSplitArm b) (z : SubperiodSplitFrozenArray b root F) :
    subperiodSplitFrozenInteraction b root r fill τ' σ' v l z =
      subperiodSplitFrozenInteraction b root r fill τ σ v l z := by
  unfold subperiodSplitFrozenInteraction
  exact congrArg (_ * ·) (congrArg₂ (· * ·)
    (subperiodRelinkPieces_factor τ σ τ' σ' F hFrozen v r 0 (.inl ()) z (fun _ ↦ fill))
    (subperiodRelinkPieces_factor τ σ τ' σ' F hFrozen v r 1 (.inl ()) z (fun _ ↦ fill)))

end
end BoseEinstein
