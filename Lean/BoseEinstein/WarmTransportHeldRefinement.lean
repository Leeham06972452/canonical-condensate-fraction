import BoseEinstein.DeletionTransportSigmaRefinement
import BoseEinstein.WarmTransportHeldStratumAccount

/-! # The full measured held refinement of a selected warm branch -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)

local notation "C" => s.PhysicalFreezeBranchRecord t.frozen
local notation "X" => Torus b.side

/-- Nonempty moving label sets arising in a fixed selected branch. -/
abbrev WarmTransportNonemptyRetainedIndex :=
  {J : Finset s.Active // J.Nonempty ∧ t.root ∉ J ∧ Disjoint J t.frozen}

local notation "Index" => s.WarmTransportNonemptyRetainedIndex t

/-- This one ordering serves every physical record in the same stratum. -/
def warmTransportRefinementOrder (j : Index) : Fin (j.val.card - 1 + 1) ↪ s.Active :=
  (s.exists_warmTransportRetainedStratum_order j.val j.property.1).choose

local notation "order" => s.warmTransportRefinementOrder t

theorem warmTransportRefinementOrder_support (j : Index) :
    deletionOrderedRouteSupport (order j) = j.val :=
  (s.exists_warmTransportRetainedStratum_order j.val j.property.1).choose_spec

theorem warmTransportRefinementOrder_noRoot (j : Index) :
    t.root ∉ deletionOrderedRouteSupport (order j) := by
  rw [s.warmTransportRefinementOrder_support t j]
  exact j.property.2.1

theorem warmTransportRefinementOrder_disjoint (j : Index) :
    Disjoint (deletionOrderedRouteSupport (order j)) t.frozen := by
  rw [s.warmTransportRefinementOrder_support t j]
  exact j.property.2.2

local notation "hRoot" => s.warmTransportRefinementOrder_noRoot t
local notation "E" j => s.warmTransportOrderedClosedRoute t (order j) (hRoot j)

/-- The inactive stratum retains its original record. On each nonempty
stratum, free positions are removed and the actual held record is kept. -/
abbrev WarmTransportRefinedHeld : Option Index → Type
  | none => C
  | some j => s.WarmTransportOrderedHeld t (order j) (hRoot j)

instance instMeasurableSpaceWarmTransportRefinedHeld (j : Option Index) :
    MeasurableSpace (s.WarmTransportRefinedHeld t j) := by
  cases j with
  | none => exact inferInstanceAs (MeasurableSpace C)
  | some j => exact inferInstanceAs (MeasurableSpace (s.WarmTransportOrderedHeld t (order j) (hRoot j)))

def warmTransportHeldRefinementCell (r : ℝ) (sites : Set X) (z : C) : Option Index :=
  let J := s.warmTransportRetainedMovingSet t r sites z.1.1
  if h : J.Nonempty then
    some ⟨J, h, s.warmTransportRetainedMovingSet_root_notMem t r sites z.1.1,
      s.warmTransportRetainedMovingSet_disjoint_frozen t r sites z.1.1⟩
  else none

local notation "cell" => s.warmTransportHeldRefinementCell t

theorem warmTransportHeldRefinementCell_eq_some (r : ℝ) (sites : Set X) (j : Index) :
    {z : C | cell r sites z = some j} = s.warmTransportClosedRetainedStratum t r sites j.val := by
  ext z
  simp only [warmTransportHeldRefinementCell, warmTransportClosedRetainedStratum, mem_ofPred_eq]
  split_ifs with h
  · simp only [Option.some.injEq, Subtype.ext_iff]
  · exact ⟨False.elim, fun he ↦ h (he ▸ j.property.1)⟩

theorem warmTransportHeldRefinementCell_eq_none (r : ℝ) (sites : Set X) :
    {z : C | cell r sites z = none} = s.warmTransportClosedRetainedStratum t r sites ∅ := by
  ext z
  simp only [warmTransportHeldRefinementCell, warmTransportClosedRetainedStratum, mem_ofPred_eq,
    ← Finset.not_nonempty_iff_eq_empty]
  split_ifs with h <;> simp [h]

theorem measurableSet_warmTransportHeldRefinementCell (r : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites) (j : Option Index) : MeasurableSet {z : C | cell r sites z = j} := by
  cases j with
  | none =>
      rw [s.warmTransportHeldRefinementCell_eq_none t]
      exact s.measurableSet_warmTransportClosedRetainedStratum t r hSites ∅
  | some j =>
      rw [s.warmTransportHeldRefinementCell_eq_some t]
      exact s.measurableSet_warmTransportClosedRetainedStratum t r hSites j.val

def warmTransportHeldRefinementRead : ∀ j : Option Index, C → s.WarmTransportRefinedHeld t j
  | none => id
  | some j => Prod.fst ∘ E j

theorem measurable_warmTransportHeldRefinementRead (j : Option Index) :
    Measurable (s.warmTransportHeldRefinementRead t j) := by
  cases j with
  | none => exact measurable_id
  | some j => exact measurable_fst.comp (E j).measurable

/-- Measured quotient onto the held record in every active retained stratum. -/
def warmTransportHeldRefinement (r : ℝ) (sites : Set X) :
    C → Σ j, s.WarmTransportRefinedHeld t j :=
  deletionRefinementMap (cell r sites) (s.warmTransportHeldRefinementRead t)

theorem measurable_warmTransportHeldRefinement (r : ℝ) {sites : Set X} (hSites : MeasurableSet sites) :
    Measurable (s.warmTransportHeldRefinement t r sites) :=
  measurable_deletionRefinementMap _ _ (s.measurableSet_warmTransportHeldRefinementCell t r hSites)
    (s.measurable_warmTransportHeldRefinementRead t)

/-- The exact contribution of one retained stratum to the refined law. -/
def warmTransportHeldFibreMeasure (r : ℝ) (sites : Set X) (P : Measure C) (j : Option Index) :
    Measure (s.WarmTransportRefinedHeld t j) :=
  deletionRefinedFibreMeasure P (cell r sites) (s.warmTransportHeldRefinementRead t) j

local notation "fibre" => s.warmTransportHeldFibreMeasure t
local notation "S" => s.warmTransportClosedRetainedStratum t

theorem warmTransportHeldFibreMeasure_none (r : ℝ) (sites : Set X) (P : Measure C) :
    fibre r sites P none = P.restrict (S r sites ∅) := by
  unfold warmTransportHeldFibreMeasure deletionRefinedFibreMeasure
  rw [s.warmTransportHeldRefinementCell_eq_none t]
  exact Measure.map_id

theorem warmTransportHeldFibreMeasure_some (r : ℝ) (sites : Set X) (P : Measure C) (j : Index) :
    fibre r sites P (some j) = ((P.restrict (S r sites j.val)).map (E j)).fst := by
  unfold warmTransportHeldFibreMeasure deletionRefinedFibreMeasure
  rw [s.warmTransportHeldRefinementCell_eq_some t]
  change _ = (((P.restrict (S r sites j.val)).map (E j)).map Prod.fst)
  rw [Measure.map_map measurable_fst (E j).measurable]
  rfl

theorem measurePreserving_warmTransportHeldRefinement (r : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites) (P : Measure C) :
    MeasurePreserving (s.warmTransportHeldRefinement t r sites) P
      (deletionSigmaEnvironment (fun _ ↦ 1) (fibre r sites P)) := by
  refine ⟨s.measurable_warmTransportHeldRefinement t r hSites, ?_⟩
  exact map_deletionRefinementMap P (cell r sites) _
    (s.measurableSet_warmTransportHeldRefinementCell t r hSites) (s.measurable_warmTransportHeldRefinementRead t)

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "closed" q => s.warmTransportPhysicalClosedRecordLaw t.frozen v r reg clearance cap visitors fill q t.selection

set_option maxHeartbeats 1600000 in
/-- The actual component of the refined physical law is the measured held
marginal of the original conditional Gibbs section on that same stratum. -/
theorem exists_markov_warmTransportHeldFibreMeasure
    {sites : Set X} (hSites : MeasurableSet sites) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (j : Index) :
    let P := ((closed q) univ)⁻¹ • closed q
    let μ := fibre r sites P (some j)
    let ρ := Measure.pi (fun _ : Fin (j.val.card - 1 + 1) ↦ (volume : Measure X))
    let w := s.warmTransportOrderedClosedRouteWeight t (order j) (hRoot j) v r reg clearance cap visitors fill q
    ∃ κ : Kernel (s.WarmTransportRefinedHeld t (some j)) (Fin (j.val.card - 1 + 1) → X),
      IsMarkovKernel κ ∧ (κ =ᵐ[μ] deletionExteriorConditional ρ w) ∧
      (P.restrict (S r sites j.val)).map (E j) = μ ⊗ₘ κ := by
  intro P μ ρ w
  obtain ⟨κ, hκ, hAE, hMap⟩ := s.exists_markov_warmTransportRetainedClosedStratum t (order j) (hRoot j)
    v r reg clearance cap visitors fill (s.warmTransportRefinementOrder_disjoint t j) sites hSites hq hq₁
  let _ : IsMarkovKernel κ := hκ
  let H := s.warmTransportOrderedHeldMeasure t (order j) (hRoot j)
  let _ : SigmaFinite H := IsFiniteMeasure.toSigmaFinite _
  let ν₀ := deletionExteriorMeasure H ρ w
  let _ : SigmaFinite ν₀ := by unfold ν₀; infer_instance
  let ν := ν₀.restrict
    (s.warmTransportClosedRetainedHeldEvent t (order j) (hRoot j) r sites)
  let _ : SigmaFinite ν := by unfold ν; infer_instance
  have hMap' : (P.restrict (S r sites j.val)).map (E j) = ν ⊗ₘ κ := by
    have h := s.warmTransportRefinementOrder_support t j
    simpa only [warmTransportClosedRetainedStratum, h] using hMap
  have hμ : μ = ν :=
    (s.warmTransportHeldFibreMeasure_some t r sites P j).trans
      ((congrArg Measure.fst hMap').trans (Measure.fst_compProd ν κ))
  exact ⟨κ, hκ, hμ.symm ▸ hAE, hμ.symm ▸ hMap'⟩

end
end BoseEinstein.OpenArmWholePeriodStitch
