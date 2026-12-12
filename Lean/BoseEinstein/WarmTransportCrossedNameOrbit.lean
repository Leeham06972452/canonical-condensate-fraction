import BoseEinstein.OpenArmWholePeriodCanonicalRawFibre
import BoseEinstein.OpenArmDeletedFreeName
import BoseEinstein.DeletionTransportRouteComplement

/-! Original-name counts on a fixed physical crossing of the warm whole-period fibre. -/

namespace BoseEinstein

open scoped Classical ENNReal

open private deletionRouteRotate deletionRouteRotate_start from BoseEinstein.DeletionTransportRouteComplement

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
  (D : Finset I) (τ σ : Equiv.Perm I)

local notation "Free" => CanonicalFreeMarks D
local notation "Left" => CanonicalAvailableAnchors D τ
local notation "Right" => CanonicalAvailableAnchors D σ
local notation "K" => canonicalFreeAssignmentPairNames D τ σ

/-- Reassigning the original names at a fixed physical crossing leaves
the actual closed permutation on every elementary leg unchanged. -/
theorem canonicalFreeAssignmentPairNames_closed_eq
    (p q : CanonicalAssignmentFibre D τ × CanonicalAssignmentFibre D σ)
    (h : ((K) p).1 = ((K) q).1) :
    p.1.val.symm * p.2.val = q.1.val.symm * q.2.val := by
  apply Equiv.ext
  intro j
  by_cases hd : p.2.val j ∈ D
  · let n := p.2.val j
    have hp₂ : p.2.val.symm n = σ.symm n := p.2.property n hd
    have hq₂ : q.2.val.symm n = σ.symm n := q.2.property n hd
    have hj : q.2.val j = n := q.2.val.eq_symm_apply.mp (by
      rw [hq₂, ← hp₂]
      exact (p.2.val.symm_apply_apply j).symm)
    change p.1.val.symm n = q.1.val.symm (q.2.val j)
    rw [hj, p.1.property n hd, q.1.property n hd]
  · let n : Free := ⟨p.2.val j, hd⟩
    let i := ((K) p).2 n
    let n' := ((K) q).2.symm i
    have hIn : ((K) q).2 n' = i := ((K) q).2.apply_symm_apply i
    have hOutP : (((K) p).1 i).val = j := by
      rw [canonicalFreeAssignmentPairNames_outgoing]
      exact p.2.val.symm_apply_apply j
    have hOutQ : (((K) q).1 i).val = q.2.val.symm n'.val := by
      rw [← hIn]
      exact canonicalFreeAssignmentPairNames_outgoing D τ σ q.1 q.2 n'
    have hj : q.2.val j = n'.val := q.2.val.eq_symm_apply.mp (by
      rw [← hOutQ, ← h, hOutP])
    change p.1.val.symm n.val = q.1.val.symm (q.2.val j)
    rw [hj, ← canonicalFreeAssignmentPairNames_incoming D τ σ p.1 p.2,
      ← canonicalFreeAssignmentPairNames_incoming D τ σ q.1 q.2, hIn]

/-- Holding the physical crossing fixed, the actual assignment fibre is
exactly one free-name bijection. -/
def warmTransportCrossedNames (cross : Left ≃ Right) :
    {p : CanonicalAssignmentFibre D τ × CanonicalAssignmentFibre D σ // ((K) p).1 = cross} ≃
      (Free ≃ Left) where
  toFun p := ((K) p.val).2
  invFun n := ⟨(K).symm (cross, n), congrArg Prod.fst ((K).apply_symm_apply (cross, n))⟩
  left_inv p := Subtype.ext (by
    have hp : (cross, ((K) p.val).2) = (K) p.val := Prod.ext p.property.symm rfl
    change (K).symm (cross, ((K) p.val).2) = p.val
    rw [hp, (K).symm_apply_apply])
  right_inv n := congrArg Prod.snd ((K).apply_symm_apply (cross, n))

/-- After choosing the original deleted name, the remaining assignments
on the two ends of a fixed physical route correspond bijectively. -/
abbrev WarmTransportCrossedEndpointAssignments (cross : Left ≃ Right) (endpoint : Left) (deleted : Free) :=
  {p : CanonicalAssignmentFibre D τ × CanonicalAssignmentFibre D σ //
    ((K) p).1 = cross ∧ (((K) p).2).symm endpoint = deleted}

local notation "Fibre" => WarmTransportCrossedEndpointAssignments D τ σ

def warmTransportCrossedEndpointAssignments {m : ℕ} (route : Fin (m + 1) ↪ Left)
    (deleted : Free) (cross : Left ≃ Right) :
    Fibre cross (route 0) deleted ≃ Fibre cross (route (Fin.last m)) deleted := by
  let e := deletionRouteRotate route
  let f := Equiv.equivCongr (Equiv.refl Free) e
  let g := (K).trans ((Equiv.refl (Left ≃ Right)).prodCongr f) |>.trans (K).symm
  have hEnds : e (route 0) = route (Fin.last m) := deletionRouteRotate_start route
  refine Equiv.subtypeEquiv g fun p ↦ ?_
  have hg : K (g p) = (((K) p).1, (((K) p).2).trans e) := (K).apply_symm_apply _
  change (((K) p).1 = cross ∧ (((K) p).2).symm (route 0) = deleted) ↔
    (((K) (g p)).1 = cross ∧ (((K) (g p)).2).symm (route (Fin.last m)) = deleted)
  rw [hg, ← hEnds]
  simp

theorem warmTransportCrossedEndpointAssignments_pairNames {m : ℕ} (route : Fin (m + 1) ↪ Left)
    (deleted : Free) (cross : Left ≃ Right)
    (p : Fibre cross (route 0) deleted) :
    (K) (warmTransportCrossedEndpointAssignments D τ σ route deleted cross p).val =
      (((K) p.val).1, (((K) p.val).2).trans (deletionRouteRotate route)) :=
  (K).apply_symm_apply _

def warmTransportCrossedSurvivingNames (cross : Left ≃ Right) (endpoint : Left) (deleted : Free)
    (p : Fibre cross endpoint deleted) : {i : Free // i ≠ deleted} ≃ {a : Left // a ≠ endpoint} :=
  openArmNameComplement deleted endpoint ⟨((K) p.val).2, p.property.2⟩

/-- The original surviving name follows its physical edge position;
the deleted name is the same on both branches. -/
theorem warmTransportCrossedEndpointAssignments_remainingNames {m : ℕ} (route : Fin (m + 1) ↪ Left)
    (deleted : Free) (cross : Left ≃ Right)
    (p : Fibre cross (route 0) deleted) (i : {j : Free // j ≠ deleted}) :
    (warmTransportCrossedSurvivingNames D τ σ cross (route (Fin.last m)) deleted
      (warmTransportCrossedEndpointAssignments D τ σ route deleted cross p)).toFun i =
      (deletionRouteComplementEquiv route).toFun
        ((warmTransportCrossedSurvivingNames D τ σ cross (route 0) deleted p).toFun i) := by
  let q := warmTransportCrossedEndpointAssignments D τ σ route deleted cross p
  apply Subtype.ext
  change ((K) q.val).2 i.val = deletionRouteRotate route (((K) p.val).2 i.val)
  rw [show (K) q.val = _ from warmTransportCrossedEndpointAssignments_pairNames D τ σ route deleted cross p]
  rfl

/-- Once exterior and edge positions are matched, the actual crossed
assignment sums have identical readouts indexed by original surviving names. -/
theorem sum_warmTransportCrossedEndpointAssignments_readout {X : Type*} {m : ℕ}
    (route : Fin (m + 1) ↪ Left) (deleted : Free) (cross : Left ≃ Right)
    (u : {a : Left // a ≠ route 0} → X) (w : {a : Left // a ≠ route (Fin.last m)} → X)
    (h : ∀ a, w (deletionRouteComplementEquiv route a) = u a)
    (test : ({i : Free // i ≠ deleted} → X) → ℝ≥0∞) :
    (∑ p : Fibre cross (route 0) deleted,
      test (fun i ↦ u ((warmTransportCrossedSurvivingNames D τ σ cross (route 0) deleted p).toFun i))) =
    ∑ q : Fibre cross (route (Fin.last m)) deleted,
      test (fun i ↦ w ((warmTransportCrossedSurvivingNames D τ σ cross (route (Fin.last m)) deleted q).toFun i)) := by
  rw [← (warmTransportCrossedEndpointAssignments D τ σ route deleted cross).sum_comp
    (fun q ↦ test (fun i ↦ w ((warmTransportCrossedSurvivingNames D τ σ cross (route (Fin.last m)) deleted q).toFun i)))]
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg test
  funext i
  exact (h _).symm.trans (congrArg w
    (warmTransportCrossedEndpointAssignments_remainingNames D τ σ route deleted cross p i).symm)

end

namespace WholePeriodCanonicalRawBranch

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

/-- A fixed physical crossing of the actual warm assignments determines
the stitched permutation before the original terminal name is drawn. -/
theorem crossedStitch_closure_eq_of_pairing
    (a a' : p.Left) (c c' : p.Right)
    (h : (canonicalFreeAssignmentPairNames p.recorded p.1 p.2.1 (a, c)).1 =
      (canonicalFreeAssignmentPairNames p.recorded p.1 p.2.1 (a', c')).1) :
    (p.crossedStitch a c).closure = (p.crossedStitch a' c').closure :=
  canonicalFreeAssignmentPairNames_closed_eq p.recorded p.1 p.2.1 (a, c) (a', c') h

end WholePeriodCanonicalRawBranch
end BoseEinstein
