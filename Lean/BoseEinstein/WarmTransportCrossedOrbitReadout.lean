import BoseEinstein.WarmTransportCrossedOrbitAggregate
import BoseEinstein.WarmTransportOrderedRouteComplement

/-! Read the actual surviving warm seam coordinates in the original names. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private rootExposedVertex_injective from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

noncomputable section

variable {b : Box} {T : Temperature} {k m : ℕ} (p : WholePeriodCanonicalRawBranch b T k)
  (a : p.Left) (c : p.Right)

local notation "D" => p.recorded
local notation "τ" => Sigma.fst p
local notation "σ" => Sigma.fst (Sigma.snd p)
local notation "In" => CanonicalAvailableAnchors D τ
local notation "Out" => CanonicalAvailableAnchors D σ
local notation "Free" => CanonicalFreeMarks D
local notation "s" => p.crossedStitch a c
local notation "t" => p.crossedTag a c
local notation "F" => OpenArmWholePeriodStitch.FreeRootTag.frozen (t)
local notation "active" => p.warmTransportCrossedFreeMark a c
local notation "X" => Torus b.side

/-- The free physical seam is included in the original exposed vertex array. -/
def warmTransportCrossedSeam : In ↪ (s).Exposed :=
  (active).trans ⟨(s).rootExposedVertex, rootExposedVertex_injective (s)⟩

local notation "seam" => p.warmTransportCrossedSeam a c

/-- Read every surviving free seam position at its physical anchor. -/
def warmTransportCrossedRemainingSeam (j : In) (z : (s).RootRemovedFreezeRecord F (active j))
    (i : {i : In // i ≠ j}) : X :=
  z.1.1 ⟨seam i.val, fun h ↦ i.property ((seam).injective h)⟩

theorem measurable_warmTransportCrossedRemainingSeam (j : In) :
    Measurable (p.warmTransportCrossedRemainingSeam a c j) :=
  Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst.fst

local notation "marks[" route "]" => Function.Embedding.trans route active
local notation "read[" route "," i "]" => p.warmTransportCrossedRemainingSeam a c (route i)
local notation "R[" route "]" => OpenArmWholePeriodStitch.warmTransportOrderedRouteComplement (s) (t) marks[route]
local notation "Fibre" => WarmTransportCrossedEndpointAssignments D τ σ

set_option maxHeartbeats 1600000 in
/-- The physical complement equivalence of full recorded vertices restricts
on the unrecorded seams to the successor/predecessor matching of free anchors. -/
theorem warmTransportCrossedRemainingSeam_routeComplement (route : Fin (m + 1) ↪ In)
    (z : (s).RootRemovedFreezeRecord F (active (route 0))) :
    ∀ i, read[route,Fin.last m] (R[route] z) (deletionRouteComplementEquiv route i) = read[route,0] z i := by
  let e := deletionRouteComplementEquiv (Function.Embedding.trans route seam)
  let h := deletionRouteComplementEquiv route
  have hRaw (i : {i : In // i ≠ route 0}) :
      (e ⟨seam i.val, fun h' ↦ i.property ((seam).injective h')⟩).val = seam (h i).val := by
    by_cases hi : i.val ∈ Set.range route
    · obtain ⟨j, hj⟩ := hi
      have hne : j ≠ 0 := fun hj' ↦ i.property (hj.symm.trans (congrArg route hj'))
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne
      have hl' : l.succ = j := by simpa only [Fin.succAbove_zero] using hl
      have hi' : route l.succ = i.val := (congrArg route hl').trans hj
      have hi : (⟨route l.succ, fun he ↦ l.succ_ne_zero (route.injective he)⟩ : {i : In // i ≠ route 0}) = i :=
        Subtype.ext hi'
      subst i
      exact (deletionRouteComplementEquiv_succ (route.trans seam) l).trans
        (congrArg seam (deletionRouteComplementEquiv_succ route l)).symm
    · have hv : seam i.val ∉ Set.range (route.trans seam) := by
        rintro ⟨j, hj⟩
        exact hi ⟨j, (seam).injective hj⟩
      exact (deletionRouteComplementEquiv_exterior (route.trans seam) _ hv).trans
        (congrArg seam (deletionRouteComplementEquiv_exterior route _ hi)).symm
  intro i
  let j : (s).RootRemovedExposed (active (route 0)) :=
    ⟨seam i.val, fun h' ↦ i.property ((seam).injective h')⟩
  let j' : (s).RootRemovedExposed (active (route (Fin.last m))) :=
    ⟨seam (h i).val, fun h' ↦ (h i).property ((seam).injective h')⟩
  have hj : e j = j' := Subtype.ext (hRaw i)
  change (R[route] z).1.1 j' = z.1.1 j
  rw [← hj]
  change (MeasurableEquiv.piCongrLeft (fun _ : {i : (s).Exposed // i ≠ (route.trans seam) (Fin.last m)} ↦ X)
    e) z.1.1 (e j) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _

/-- Every recorded exposed position and all exterior and frozen lifts,
before assigning names to the surviving free seams. -/
abbrev WarmTransportCrossedRecordedExterior :=
  (({j : (s).Exposed // j ∉ Set.range seam} → X) × (s).ExteriorLiftArray) × (FrozenArm F → (s).FreezeArm)

local notation "Obs" => p.WarmTransportCrossedRecordedExterior a c

def warmTransportCrossedRecordedExteriorRead (j : In) (z : (s).RootRemovedFreezeRecord F (active j)) :
    Obs :=
  ((fun i ↦ z.1.1 ⟨i.val, fun h ↦ i.property ⟨j, h.symm⟩⟩, z.1.2), z.2)

local notation "obs[" j "]" => p.warmTransportCrossedRecordedExteriorRead a c j

theorem measurable_warmTransportCrossedRecordedExteriorRead (j : In) : Measurable (obs[j]) :=
  ((Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst.fst).prodMk
    measurable_fst.snd).prodMk measurable_snd

/-- Matching the surviving route slots leaves the full recorded exterior, including
all the non-free exposed coordinates, literally fixed. -/
theorem warmTransportCrossedRecordedExteriorRead_routeComplement (route : Fin (m + 1) ↪ In)
    (z : (s).RootRemovedFreezeRecord F (active (route 0))) :
    obs[route (Fin.last m)] (R[route] z) = obs[route 0] z := by
  refine Prod.ext (Prod.ext (funext fun i ↦ ?_) rfl) rfl
  let mark := route.trans seam
  let e := deletionRouteComplementEquiv mark
  have hi : i.val ∉ Set.range mark := by
    rintro ⟨j, hj⟩
    exact i.property ⟨route j, hj⟩
  let i₁ : {j // j ≠ mark 0} := ⟨i.val, fun h ↦ hi ⟨0, h.symm⟩⟩
  let i₂ : {j // j ≠ mark (Fin.last m)} := ⟨i.val, fun h ↦ hi ⟨Fin.last m, h.symm⟩⟩
  have he : e i₁ = i₂ := Subtype.ext (deletionRouteComplementEquiv_exterior mark i.val hi)
  change (R[route] z).1.1 i₂ = z.1.1 i₁
  rw [← he]
  change (MeasurableEquiv.piCongrLeft (fun _ : {j // j ≠ mark (Fin.last m)} ↦ X) e) z.1.1 (e i₁) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _

/-- The complete physical survivor data with the surviving seams given their
original names. The original deleted name is fixed in the output type. -/
def warmTransportCrossedNamedRemainder (cross : In ≃ Out) (j : In) (deleted : Free)
    (names : Fibre cross j deleted) (z : (s).RootRemovedFreezeRecord F (active j)) :
    Obs × ({i : Free // i ≠ deleted} → X) :=
  (obs[j] z, fun i ↦ p.warmTransportCrossedRemainingSeam a c j z
    (warmTransportCrossedSurvivingNames D τ σ cross j deleted names i))

theorem measurable_warmTransportCrossedNamedRemainder (cross : In ≃ Out) (j : In) (deleted : Free)
    (names : Fibre cross j deleted) :
    Measurable (p.warmTransportCrossedNamedRemainder a c cross j deleted names) :=
  (p.measurable_warmTransportCrossedRecordedExteriorRead a c j).prodMk
    (Measurable.of_eval fun i ↦
      (measurable_pi_apply (warmTransportCrossedSurvivingNames D τ σ cross j deleted names i)).comp
        (p.measurable_warmTransportCrossedRemainingSeam a c j))

/-- The paired actual original assignments produce exactly the same
recorded data and surviving named positions on the two route deletions. -/
theorem warmTransportCrossedNamedRemainder_routeComplement (route : Fin (m + 1) ↪ In)
    (cross : In ≃ Out) (deleted : Free) (names : Fibre cross (route 0) deleted)
    (z : (s).RootRemovedFreezeRecord F (active (route 0))) :
    p.warmTransportCrossedNamedRemainder a c cross (route (Fin.last m)) deleted
      (warmTransportCrossedEndpointAssignments D τ σ route deleted cross names) (R[route] z) =
      p.warmTransportCrossedNamedRemainder a c cross (route 0) deleted names z := by
  refine Prod.ext (p.warmTransportCrossedRecordedExteriorRead_routeComplement a c route z) (funext fun i ↦ ?_)
  have hi := warmTransportCrossedEndpointAssignments_remainingNames D τ σ route deleted cross names i
  exact (congrArg (p.warmTransportCrossedRemainingSeam a c (route (Fin.last m)) (R[route] z)) hi).trans
    (p.warmTransportCrossedRemainingSeam_routeComplement a c route z _)

end
end BoseEinstein.WholePeriodCanonicalRawBranch
