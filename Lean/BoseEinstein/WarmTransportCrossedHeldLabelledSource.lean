import BoseEinstein.WarmTransportCrossedHeldRejection
import BoseEinstein.WarmTransportHeldLabelledRestriction

/-! # The actual labelled sampler on all crossed held strata -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1700000

variable {b : Box} {T : Temperature} {k base depth : ℕ}

local notation "X" => Torus b.side
local notation "Index" => WarmTransportCrossedHeldSourceIndex b T k
local notation "Fibre" => WarmTransportCrossedHeldSourceFibre (b := b) (T := T) (k := k)
local notation "Active" => WarmTransportCrossedHeldActiveIndex b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k
local notation "B[" z "]" => (rep z.1).warmTransportCrossedOrbitRepresentative z.2.1
local notation "st[" z "]" => (rep z.1).crossedStitch (B[z]).1 (B[z]).2
local notation "res[" z "]" => (rep z.1).warmTransportCrossedReservedAnchor
local notation "tag[" z "]" => (rep z.1).warmTransportCrossedAuxiliaryTag (B[z]).1 (B[z]).2 res[z]
local notation "ord[" z "]" => (rep z.1).warmTransportCrossedHeldOrder z.2.2
local notation "mark[" z "]" => (ord[z]).trans ((rep z.1).warmTransportCrossedFreeMark (B[z]).1 (B[z]).2)
local notation "root[" z "]" => (rep z.1).warmTransportCrossedAuxiliaryTag_notMem (B[z]).1 (B[z]).2
  ord[z] res[z] ((rep z.1).warmTransportCrossedHeldOrder_noReserve z.2.2)
local notation "frozen[" z "]" => ((rep z.1).warmTransportCrossedRouteSupport (B[z]).1 (B[z]).2 ord[z]).1
local notation "fill[" z "]" => (rep z.1).stitch.canonicalFreezeFill (rep z.1).tag.root

/-- The inactive fibre has one dummy assignment; a physical fibre uses
the label count of its original retained support. -/
abbrev warmTransportCrossedHeldLabelCount : Index → ℕ
  | .inl _ => 1
  | .inr z => z.2.2.val.card - 1 + 1

variable (hb : 4 ≤ base) (x y : ℕ → Child base)

local notation "Path" => WarmRouteOutput base depth x y
local notation "D[" z "]" => Path × (Child (base ^ depth) → Fin (warmTransportCrossedHeldLabelCount z))

private def warmTransportCrossedHeldActiveLabelledRoute (quota : ℕ)
    (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
    (α : ℝ) (region : Child (base ^ depth) → Set X) (hα : 0 ≤ α) (z : Active) :
    Kernel (Fibre (.inr z)) (D[.inr z]) := by
  let p := rep z.1
  let cross := z.2.1
  let j := z.2.2
  let ac := p.warmTransportCrossedOrbitRepresentative cross
  let st := p.crossedStitch ac.1 ac.2
  let reserve := p.warmTransportCrossedReservedAnchor
  let t := p.warmTransportCrossedAuxiliaryTag ac.1 ac.2 reserve
  let order := p.warmTransportCrossedHeldOrder j
  let marks := order.trans (p.warmTransportCrossedFreeMark ac.1 ac.2)
  let hRoot := p.warmTransportCrossedAuxiliaryTag_notMem ac.1 ac.2 order reserve (p.warmTransportCrossedHeldOrder_noReserve j)
  let hFrozen := (p.warmTransportCrossedRouteSupport ac.1 ac.2 order).1
  let fill := p.stitch.canonicalFreezeFill p.tag.root
  change Kernel (st.WarmTransportOrderedHeld t marks hRoot) (Path × (Child (base ^ depth) → Fin (j.val.card - 1 + 1)))
  exact st.warmTransportHeldLabelledRoute (depth := depth) t marks hRoot hFrozen
    v r reg clearance cap visitors quota fill hb x y α region hα

/-- Use the exact labelled recursive kernel on each physical held fibre.
All inactive mass stays on the original rejection outcome. -/
def warmTransportCrossedHeldSourceLabelledRoute (quota : ℕ)
    (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
    (α : ℝ) (region : Child (base ^ depth) → Set X) (hα : 0 ≤ α) :
    ∀ z : Index, Kernel (Fibre z) (D[z])
  | .inl _ => Kernel.const _ (Measure.dirac (WarmRouteOutput.rejected, fun _ ↦ 0))
  | .inr z => warmTransportCrossedHeldActiveLabelledRoute (depth := depth) hb x y quota v r reg clearance cap visitors
      α region hα z

variable (quota : ℕ) (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)
  (α : ℝ) (region : Child (base ^ depth) → Set (Torus b.side)) (hα : 0 ≤ α)

local notation "R" => warmTransportCrossedHeldSourceLabelledRoute (T := T) (k := k) hb x y quota
  v r reg clearance cap visitors α region hα

instance isMarkovKernel_warmTransportCrossedHeldSourceLabelledRoute (z : Index) : IsMarkovKernel (R z) := by
  cases z with
  | inl z => unfold warmTransportCrossedHeldSourceLabelledRoute; infer_instance
  | inr z =>
    exact (st[z]).isMarkovKernel_warmTransportHeldLabelledRoute tag[z] mark[z] root[z] frozen[z]
      v r reg clearance cap visitors quota fill[z] hb x y α region hα

theorem warmTransportCrossedHeldSourceLabelledRoute_inr (z : Active) :
    R (.inr z) = (st[z]).warmTransportHeldLabelledRoute (depth := depth) tag[z] mark[z] root[z] frozen[z]
      v r reg clearance cap visitors quota fill[z] hb x y α region hα := rfl

/-- Keep precisely the nonrejected physical path outcomes. -/
def warmTransportCrossedHeldSourceLabelledAcceptance (z : Index) : Set (Fibre z × D[z]) :=
  {a | a.2.1 ≠ WarmRouteOutput.rejected}

theorem measurableSet_warmTransportCrossedHeldSourceLabelledAcceptance (z : Index) :
    MeasurableSet (warmTransportCrossedHeldSourceLabelledAcceptance (base := base) (depth := depth) x y z) :=
  (measurable_fst.comp measurable_snd) (measurableSet_singleton (_ : Path)).compl

local notation "A[" z "]" => warmTransportCrossedHeldSourceLabelledAcceptance (b := b) (T := T) (k := k)
  (base := base) (depth := depth) x y z
local notation "R₀" => warmTransportCrossedHeldSourceFibreRoute (b := b) (T := T) (k := k)
  r (depth := depth) hb x y quota

/-- Forgetting the sampled labels gives the original recursive route law on
each fibre. The inactive fibre remains a point mass at rejection. -/
theorem warmTransportCrossedHeldSourceLabelledRoute_fst (z : Index) (a : Fibre z) :
    (R z a).fst = R₀ z a := by
  cases z with
  | inl _ =>
    change ((Measure.dirac (WarmRouteOutput.rejected, fun _ : Child (base ^ depth) ↦ (0 : Fin 1)) :
      Measure (Path × (Child (base ^ depth) → Fin 1))).map Prod.fst) = Measure.dirac WarmRouteOutput.rejected
    exact Measure.map_dirac' (measurable_fst : Measurable (Prod.fst : Path × (Child (base ^ depth) → Fin 1) → Path)) _
  | inr z =>
    exact (st[z]).warmTransportHeldLabelledRoute_fst tag[z] mark[z] root[z] frozen[z]
      v r reg clearance cap visitors quota fill[z] hb x y α region hα a

/-- The labelled kernel preserves the original acceptance probability on
every crossed stratum, including the rejected complement. -/
theorem warmTransportCrossedHeldSourceLabelledRoute_acceptance (z : Index) (a : Fibre z) :
    warmTransportRouteAcceptance (R z) A[z] a =
      warmTransportRouteAcceptance (R₀ z) (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) a := by
  cases z with
  | inl z =>
    simp [warmTransportRouteAcceptance, warmTransportCrossedHeldSourceLabelledRoute,
      warmTransportCrossedHeldSourceLabelledAcceptance, warmTransportCrossedHeldSourceFibreRoute,
      Kernel.const_apply, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  | inr z =>
    exact (st[z]).warmTransportHeldLabelledRoute_acceptance tag[z] mark[z] root[z] frozen[z]
      v r reg clearance cap visitors quota fill[z] hb x y α region hα a

/-- The original recursive decision accepts the entire labelled draw or
returns rejection with probability one at each held record. -/
theorem warmTransportCrossedHeldSourceLabelledRoute_acceptance_eq_zero_or_one (z : Index) (a : Fibre z) :
    warmTransportRouteAcceptance (R z) A[z] a = 0 ∨ warmTransportRouteAcceptance (R z) A[z] a = 1 := by
  rw [warmTransportCrossedHeldSourceLabelledRoute_acceptance]
  cases z with
  | inl z =>
    left
    simp [warmTransportRouteAcceptance, warmTransportCrossedHeldSourceFibreRoute,
      Kernel.const_apply, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  | inr z =>
    rw [show R₀ (.inr z) = (st[z]).warmTransportHeldPhysicalKernel tag[z] mark[z] root[z] r quota
      (depth := depth) hb x y from rfl, (st[z]).warmTransportHeldPhysicalKernel_acceptance tag[z] mark[z] root[z] r quota hb x y]
    unfold Set.indicator
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- In the assembled labelled model, the real rejection cost is the one
already measured on the original closed canonical law. -/
theorem integral_one_sub_warmTransportCrossedHeldSourceLabelledRoute_acceptance_eq_original
    (q : ℝ) {sites : Set X} (hSites : MeasurableSet sites)
    (hSubset : torusMeshCell b.side (ancestor x depth) ⊆ sites) (hQuota : 1 < quota)
    (hProb : IsProbabilityMeasure (warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q)) :
    (∫ z : WarmTransportCrossedHeldSource b T k,
      1 - warmTransportRouteAcceptance (R z.1) A[z.1] z.2 ∂
        warmTransportCrossedHeldSourceMeasure v r reg clearance cap visitors α q sites) =
      ∫ z, 1 - warmTransportRouteAcceptance
        (warmTransportRetainedPhysicalKernel b T k r quota (depth := depth) hb x y)
        (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) z ∂
          warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q := by
  simp_rw [warmTransportCrossedHeldSourceLabelledRoute_acceptance]
  exact integral_one_sub_warmTransportCrossedHeldSource_acceptance_eq_original v r reg clearance cap
    visitors hb x y quota α q hSites hSubset hQuota hProb

end
end BoseEinstein
