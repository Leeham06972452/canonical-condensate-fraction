import BoseEinstein.WarmTransportReservedHeldRefinement
import BoseEinstein.WarmTransportHeldPhysicalRoute

/-! The original route law factors through the reserved held environment. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 170000

open private warmTransportReserveSelected from BoseEinstein.WarmTransportReservedEnvironment

variable (b : Box) (T : Temperature) (k : ℕ) (r : ℝ) (quota : ℕ)
  {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base)

local notation "B" => WarmTransportClosedBranch b
local notation "X" => Torus b.side
local notation "st[" a "]" => warmTransportClosedStitch b T k a
local notation "tag[" a "," i "]" => warmTransportReservedTag b T k a i
local notation "Closed" => WarmTransportClosedEnvironment b T k
local notation "Held" => WarmTransportReservedHeldEnvironment b T k
local notation "Path" => WarmRouteOutput base depth x y
local notation "route" => warmTransportRetainedPhysicalKernel b T k r quota (depth := depth) hb x y

def warmTransportReservedHeldFibreRouteKernel (a : B) (i : WarmTransportReservedSelection b T k a) :
    ∀ j, Kernel ((st[a]).WarmTransportRefinedHeld (tag[a,i]) j) Path
  | none => Kernel.const _ (Measure.dirac WarmRouteOutput.rejected)
  | some j => (st[a]).warmTransportHeldPhysicalKernel (tag[a,i])
      ((st[a]).warmTransportRefinementOrder (tag[a,i]) j)
      ((st[a]).warmTransportRefinementOrder_noRoot (tag[a,i]) j) r quota hb x y

local notation "fibreRoute" => warmTransportReservedHeldFibreRouteKernel b T k r quota (depth := depth) hb x y

instance isMarkovKernel_warmTransportReservedHeldFibreRouteKernel (a : B)
    (i : WarmTransportReservedSelection b T k a) (j : Option ((st[a]).WarmTransportNonemptyRetainedIndex (tag[a,i]))) :
    IsMarkovKernel (fibreRoute a i j) := by
  cases j <;> unfold warmTransportReservedHeldFibreRouteKernel <;> infer_instance

def warmTransportReservedHeldSectionRouteKernel (a : B) :
    ∀ i, Kernel (WarmTransportReservedHeldSection b T k a i) Path
  | .inl _ => Kernel.const _ (Measure.dirac WarmRouteOutput.rejected)
  | .inr (.inl _) => Kernel.const _ (Measure.dirac WarmRouteOutput.rejected)
  | .inr (.inr i) => deletionSigmaKernel (fibreRoute a i)

local notation "sectionRoute" => warmTransportReservedHeldSectionRouteKernel b T k r quota (depth := depth) hb x y

instance isMarkovKernel_warmTransportReservedHeldSectionRouteKernel (a : B)
    (i : WarmTransportReservedBranchIndex b T k a) :
    IsMarkovKernel (sectionRoute a i) := by
  rcases i with i | i | i <;> unfold warmTransportReservedHeldSectionRouteKernel <;> infer_instance

/-- Sample the original recursive route from the actual held record on each
nonempty stratum. The other strata contribute their rejected outcome. -/
def warmTransportReservedHeldRouteKernel : Kernel Held Path :=
  deletionSigmaKernel fun a ↦ deletionSigmaKernel (sectionRoute a)

local notation "heldRoute" => warmTransportReservedHeldRouteKernel b T k r quota (depth := depth) hb x y

instance isMarkovKernel_warmTransportReservedHeldRouteKernel : IsMarkovKernel heldRoute := by
  unfold warmTransportReservedHeldRouteKernel
  infer_instance

local notation "read" => warmTransportReservedHeldRead b T k r

/-- The actual held record delivers the original route draw on each
reserved section, including an empty retained moving set. -/
theorem warmTransportReservedHeldRouteKernel_read_reserved {sites : Set X}
    (hSubset : torusMeshCell b.side (ancestor x depth) ⊆ sites) (hQuota : 1 < quota)
    (a : B) (i : WarmTransportReservedSelection b T k a)
    (z : (st[a]).PhysicalFreezeBranchRecord (tag[a,i]).frozen) :
    heldRoute (read sites ⟨a, .inr (.inr i), z⟩) =
      route (warmTransportFreeRootClosedEnvironment b T k a (tag[a,i]) z) := by
  let t := tag[a,i]
  let cell := (st[a]).warmTransportHeldRefinementCell t r sites
  change fibreRoute a i (cell z) ((st[a]).warmTransportHeldRefinementRead t (cell z) z) = _
  generalize hj : cell z = j
  cases j with
  | none =>
    have hEmpty : (st[a]).warmTransportRetainedMovingSet t r sites z.1.1 = ∅ := by
      have hMem : z ∈ {z | (st[a]).warmTransportHeldRefinementCell t r sites z = none} := hj
      rw [(st[a]).warmTransportHeldRefinementCell_eq_none t r sites] at hMem
      exact hMem
    exact (warmTransportRetainedPhysicalKernel_eq_dirac_of_empty_retainedSet b T k r quota a t
      hb x y z sites hSubset hEmpty hQuota).symm
  | some j =>
    exact (warmTransportRetainedPhysicalKernel_eq_heldPhysicalKernel b T k r quota a t
      ((st[a]).warmTransportRefinementOrder t j) ((st[a]).warmTransportRefinementOrder_noRoot t j) hb x y z).symm

/-- Reserving a mark and passing to held records preserves the original
route distribution for every physical record. -/
theorem warmTransportReservedHeldRouteKernel_read_reserveEnvironment {sites : Set X}
    (hSubset : torusMeshCell b.side (ancestor x depth) ⊆ sites) (hQuota : 1 < quota) (z : Closed) :
    heldRoute (read sites (warmTransportReserveEnvironment b T k z)) = route z := by
  have hPositive : (0 : ℝ≥0∞) < quota := by exact_mod_cast (zero_lt_one.trans hQuota)
  obtain ⟨a, z | ⟨i, z⟩⟩ := z
  · exact (warmTransportRetainedPhysicalKernel_eq_dirac_of_start_shortage b T k r quota hb x y
      ⟨a, .inl z⟩ hPositive).symm
  · let available := Nonempty (WarmTransportFreeRootCandidate b T k a i)
    by_cases h : available
    · have hMap : warmTransportReserveSelected b T k a ⟨i, z⟩ = ⟨.inr (.inr ⟨i, h⟩), z⟩ :=
        dite_eq_left h
      change heldRoute (read sites ⟨a, warmTransportReserveSelected b T k a ⟨i, z⟩⟩) = _
      rw [hMap]
      exact warmTransportReservedHeldRouteKernel_read_reserved b T k r quota hb x y hSubset hQuota a ⟨i, h⟩ z
    · have hMap : warmTransportReserveSelected b T k a ⟨i, z⟩ = ⟨.inr (.inl ⟨i, h⟩), z⟩ :=
        dite_eq_right h
      change heldRoute (read sites ⟨a, warmTransportReserveSelected b T k a ⟨i, z⟩⟩) = _
      rw [hMap]
      have hCount := (st[a]).warmTransportObservedTerminalCount_eq_zero_of_no_free_root i.1.val r i.2 h
        (torusMeshCell b.side (ancestor x depth)) univ z
      symm
      apply warmTransportRetainedPhysicalKernel_eq_dirac_of_start_shortage
      change (st[a]).warmTransportObservedTerminalCount i.1.val r i.2
        (torusMeshCell b.side (ancestor x depth)) univ z < _
      rwa [hCount]

/-- The global held mixture gives exactly the original route law, carrying
the canonical branch weights and the original rejection mass. -/
theorem warmTransportReservedHeldRouteKernel_comp (v : Interaction) (reg clearance : ℝ) (cap visitors : ℕ)
    (α q : ℝ) {sites : Set X} (hSites : MeasurableSet sites)
    (hSubset : torusMeshCell b.side (ancestor x depth) ⊆ sites) (hQuota : 1 < quota) :
    heldRoute ∘ₘ warmTransportReservedHeldEnvironmentMeasure b T k v r reg clearance cap visitors α q sites =
      route ∘ₘ warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q := by
  ext A hA
  rw [← map_warmTransportReservedHeldRead_reserveEnvironment b T k v r reg clearance cap visitors α q hSites,
    Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_map ((heldRoute).measurable_coe hA) ((measurable_warmTransportReservedHeldRead b T k r hSites).comp
      (measurable_warmTransportReserveEnvironment b T k))]
  exact lintegral_congr fun z ↦
    congrArg (fun μ : Measure Path ↦ μ A)
      (warmTransportReservedHeldRouteKernel_read_reserveEnvironment b T k r quota hb x y hSubset hQuota z)

/-- Dropping the moving positions also preserves the joint law of the held
environment and the sampled route, including rejected outcomes. -/
theorem map_warmTransportReservedHeldRead_compProd (v : Interaction) (reg clearance : ℝ) (cap visitors : ℕ)
    (α q : ℝ) {sites : Set X} (hSites : MeasurableSet sites)
    (hSubset : torusMeshCell b.side (ancestor x depth) ⊆ sites) (hQuota : 1 < quota)
    [SFinite (warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q)] :
    ((warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q) ⊗ₘ route).map
      (fun p ↦ (read sites (warmTransportReserveEnvironment b T k p.1), p.2)) =
      (warmTransportReservedHeldEnvironmentMeasure b T k v r reg clearance cap visitors α q sites) ⊗ₘ heldRoute := by
  let μ := warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q
  let F := read sites ∘ warmTransportReserveEnvironment b T k
  have hF : Measurable F := (measurable_warmTransportReservedHeldRead b T k r hSites).comp
    (measurable_warmTransportReserveEnvironment b T k)
  let G (p : Closed × Path) : Held × Path := (F p.1, p.2)
  have hG : Measurable G := (hF.comp measurable_fst).prodMk measurable_snd
  apply Measure.ext_of_lintegral
  intro f hf
  have hFG : Measurable (fun p : Closed × Path ↦ f (G p)) := hf.comp hG
  have hInner : Measurable (fun h : Held ↦ ∫⁻ p, f (h, p) ∂(heldRoute h)) := hf.lintegral_kernel_prod_right'
  have hLaw : μ.map F = warmTransportReservedHeldEnvironmentMeasure b T k v r reg clearance cap visitors α q sites :=
    map_warmTransportReservedHeldRead_reserveEnvironment b T k v r reg clearance cap visitors α q hSites
  change (∫⁻ p, f p ∂(μ ⊗ₘ route).map G) = _
  rw [← hLaw, lintegral_map hf hG, Measure.lintegral_compProd hFG, Measure.lintegral_compProd hf,
    lintegral_map hInner hF]
  apply lintegral_congr
  intro z
  change (∫⁻ p, f (F z, p) ∂(route z)) = ∫⁻ p, f (F z, p) ∂(heldRoute (F z))
  have hRoute : heldRoute (F z) = route z :=
    warmTransportReservedHeldRouteKernel_read_reserveEnvironment b T k r quota hb x y hSubset hQuota z
  rw [hRoute]

end
end BoseEinstein
