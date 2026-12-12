import BoseEinstein.WarmTransportCrossedNameOrbit
import BoseEinstein.WarmTransportOrderedClosedRouteLaw

/-! Physical warm routes may move every free anchor selected by their site labels. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)
  (a : p.Left) (c : p.Right)

local notation "s" => p.stitch
local notation "t" => p.tag
local notation "s'" => p.crossedStitch a c
local notation "t'" => p.crossedTag a c
local notation "A" => CanonicalAvailableAnchors p.recorded (Sigma.fst p)

/-- Each free incoming anchor is an eligible active physical mark in the
crossed branch. It uses its own leg index in the common physical order. -/
def warmTransportCrossedFreeMark : A ↪ (s').Active where
  toFun j := ⟨j.val, by
    have h := (s).active_of_not_mem_recordedNames t (p.1 j.val) j.property
    exact (p.1.symm_apply_apply j.val) ▸ h⟩
  inj' _ _ h := Subtype.ext (congrArg (fun j : (s').Active ↦ j.val) h)

local notation "active" => p.warmTransportCrossedFreeMark a c

theorem warmTransportCrossedFreeMark_unfrozen (j : A) : active j ∉ (t').frozen := by
  intro h
  exact j.property ((s).mem_recordedNames_of_frozen t (active j) h)

theorem warmTransportCrossedFreeMark_not_selected (j : A) (e : RemainingArm (t').frozen)
    (he : (t').selection e = true) : e.val.1 ≠ active j := by
  intro hj
  have hName := (s).mem_recordedNames_of_selected t e he
  change p.1 e.val.1.val ∈ p.recorded at hName
  rw [hj] at hName
  exact j.property hName

/-- Choosing a different free auxiliary mark changes only the
distinguished index of the same frozen set and selection. -/
def warmTransportCrossedAuxiliaryTag (j : A) : (s').FreeRootTag where
  frozen := (t').frozen
  selection := (t').selection
  root := active j
  root_unfrozen := p.warmTransportCrossedFreeMark_unfrozen a c j
  root_unselected d := by
    let e : RemainingArm (t').frozen := ⟨(active j, d), p.warmTransportCrossedFreeMark_unfrozen a c j⟩
    change (t').selection e = false
    cases h : (t').selection e
    · rfl
    · exact (p.warmTransportCrossedFreeMark_not_selected a c j e h rfl).elim

local notation "S[" route "]" => deletionOrderedRouteSupport (Function.Embedding.trans route active)

/-- The actual crossed warm route moves only unrecorded coordinates, so
its moving labels are disjoint from both frozen and positively selected arms. -/
theorem warmTransportCrossedRouteSupport {m : ℕ} (route : Fin (m + 1) ↪ A) :
    Disjoint S[route] (t').frozen ∧
      ∀ e : RemainingArm (t').frozen, (t').selection e = true → e.val.1 ∉ S[route] := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro j hj hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact p.warmTransportCrossedFreeMark_unfrozen a c (route i) hf
  · intro e he hS
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hS
    exact p.warmTransportCrossedFreeMark_not_selected a c (route i) e he hi.symm

/-- A free physical anchor outside the route can be used to split the
closed record. The original deleted name can still be chosen at either end. -/
theorem warmTransportCrossedAuxiliaryTag_notMem {m : ℕ} (route : Fin (m + 1) ↪ A)
    (j : A) (hj : j ∉ Set.range route) :
    (p.warmTransportCrossedAuxiliaryTag a c j).root ∉ S[route] := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact hj ⟨i, (active).injective hi⟩

set_option maxHeartbeats 1250000 in
/-- The measured selected crossed branch itself disintegrates on the
common held record and the physical route. Every route mark is free
by construction. -/
theorem map_normalized_wholePeriodCanonicalTerminalSelectedRecord_route
    (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {m : ℕ} (route : Fin (m + 1) ↪ A) (j : A) (hj : j ∉ Set.range route) :
    let t₀ := p.warmTransportCrossedAuxiliaryTag a c j
    let mark := route.trans active
    let hRoot := p.warmTransportCrossedAuxiliaryTag_notMem a c route j hj
    let fill := (s).canonicalFreezeFill (t).root
    let P := wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c q
    let ν := (s').warmTransportOrderedHeldMeasure t₀ mark hRoot
    let ρ := Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure (Torus b.side)))
    let W := (s').warmTransportOrderedClosedRouteWeight t₀ mark hRoot v r reg clearance cap visitors fill q
    ((P Set.univ)⁻¹ • P).map ((s').warmTransportOrderedClosedRoute t₀ mark hRoot) =
      (deletionExteriorMeasure ν ρ W) ⊗ₘ deletionExteriorConditional ρ W := by
  intro t₀ mark hRoot fill P ν ρ W
  have hP := wholePeriodCanonicalTerminalSelectedRecord_eq_closed v r reg clearance cap visitors p a c q
  change ((P Set.univ)⁻¹ • P).map ((s').warmTransportOrderedClosedRoute t₀ mark hRoot) = _
  unfold P
  rw [hP]
  exact (s').map_normalized_warmTransportPhysicalClosedRecordLaw_orderedRoute t₀ mark hRoot
    v r reg clearance cap visitors fill (p.warmTransportCrossedRouteSupport a c route).1 hq hq₁

end
end BoseEinstein.WholePeriodCanonicalRawBranch
