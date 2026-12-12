import BoseEinstein.WarmTransportReservedObservedBudget
import BoseEinstein.WarmTransportHeldRefinement

/-! The reserved physical law on the actual held records, with its canonical weights. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 170000

variable (b : Box) (T : Temperature) (k : ℕ)

local notation "B" => WarmTransportClosedBranch b
local notation "X" => Torus b.side
local notation "st[" a "]" => warmTransportClosedStitch b T k a
local notation "tag[" a "," i "]" => warmTransportReservedTag b T k a i
local notation "J[" a "]" => WarmTransportReservedBranchIndex b T k a
local notation "R[" a "]" => WarmTransportReservedSectionRecord b T k a
local notation "source[" a "]" => WarmTransportReservedBranchRecord b T k a
local notation "Source" => WarmTransportReservedEnvironment b T k

/-- The sections without a reserved root keep their records. A section with
a reserved root carries the retained stratum and its actual held record. -/
abbrev WarmTransportReservedHeldSection (a : B) : J[a] → Type
  | .inl i => R[a] (.inl i)
  | .inr (.inl i) => R[a] (.inr (.inl i))
  | .inr (.inr i) => Σ j, (st[a]).WarmTransportRefinedHeld (tag[a,i]) j

local notation "H[" a "]" => WarmTransportReservedHeldSection b T k a

instance instMeasurableSpaceWarmTransportReservedHeldSection (a : B) (i : J[a]) :
    MeasurableSpace (H[a] i) :=
  match i with
  | .inl i => inferInstanceAs (MeasurableSpace (R[a] (.inl i)))
  | .inr (.inl i) => inferInstanceAs (MeasurableSpace (R[a] (.inr (.inl i))))
  | .inr (.inr i) => inferInstanceAs (MeasurableSpace (Σ j, (st[a]).WarmTransportRefinedHeld (tag[a,i]) j))

abbrev WarmTransportReservedHeldBranch (a : B) := Σ i, H[a] i

abbrev WarmTransportReservedHeldEnvironment := Σ a : B, WarmTransportReservedHeldBranch b T k a

local notation "Target" => WarmTransportReservedHeldEnvironment b T k

def warmTransportReservedHeldSectionRead (r : ℝ) (sites : Set X) (a : B) :
    ∀ i : J[a], R[a] i → H[a] i
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr i) => (st[a]).warmTransportHeldRefinement (tag[a,i]) r sites

local notation "read" => warmTransportReservedHeldSectionRead b T k

theorem measurable_warmTransportReservedHeldSectionRead (r : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites) (a : B) (i : J[a]) : Measurable (read r sites a i) := by
  rcases i with i | i | i
  · exact measurable_id
  · exact measurable_id
  · exact (st[a]).measurable_warmTransportHeldRefinement (tag[a,i]) r hSites

def warmTransportReservedHeldBranchRead (r : ℝ) (sites : Set X) (a : B) (p : source[a]) :
    WarmTransportReservedHeldBranch b T k a :=
  ⟨p.1, read r sites a p.1 p.2⟩

theorem measurable_warmTransportReservedHeldBranchRead (r : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites) (a : B) :
    Measurable (warmTransportReservedHeldBranchRead b T k r sites a) :=
  measurable_deletionSigmaFamily fun i ↦ (measurableEmbedding_deletionSigmaMk i).measurable.comp
    (measurable_warmTransportReservedHeldSectionRead b T k r hSites a i)

/-- Keep the canonical branch and selection tags and read the held geometry. -/
def warmTransportReservedHeldRead (r : ℝ) (sites : Set X) (z : Source) : Target :=
  ⟨z.1, warmTransportReservedHeldBranchRead b T k r sites z.1 z.2⟩

theorem measurable_warmTransportReservedHeldRead (r : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites) : Measurable (warmTransportReservedHeldRead b T k r sites) :=
  measurable_deletionSigmaFamily fun a ↦ (measurableEmbedding_deletionSigmaMk a).measurable.comp
    (measurable_warmTransportReservedHeldBranchRead b T k r hSites a)

private theorem map_deletionSigmaEnvironment_fibres {A : Type*} {D E : A → Type*}
    [Fintype A] [∀ a, MeasurableSpace (D a)] [∀ a, MeasurableSpace (E a)]
    (w : A → ℝ≥0∞) (μ : ∀ a, Measure (D a)) (f : ∀ a, D a → E a)
    (hf : ∀ a, Measurable (f a)) :
    (deletionSigmaEnvironment w μ).map (fun z ↦ ⟨z.1, f z.1 z.2⟩) =
      deletionSigmaEnvironment w (fun a ↦ (μ a).map (f a)) := by
  let g (z : Σ a, D a) : Σ a, E a := ⟨z.1, f z.1 z.2⟩
  have hg : Measurable g := measurable_deletionSigmaFamily fun a ↦
    (measurableEmbedding_deletionSigmaMk a).measurable.comp (hf a)
  change (deletionSigmaEnvironment w μ).map g = _
  rw [deletionSigmaEnvironment, ← Measure.sum_fintype, Measure.map_sum hg.aemeasurable, Measure.sum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.map_smul _ hg.aemeasurable, Measure.map_map hg
    (measurableEmbedding_deletionSigmaMk (E := D) a).measurable, Measure.map_map
    (measurableEmbedding_deletionSigmaMk (E := E) a).measurable (hf a)]
  rfl

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "sectionLaw" => warmTransportReservedSectionMeasure b T k v r reg clearance cap visitors
local notation "branchLaw" => warmTransportReservedBranchMeasure b T k v r reg clearance cap visitors
local notation "globalLaw" => warmTransportReservedEnvironmentMeasure b T k v r reg clearance cap visitors
local notation "physical" => warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors
local notation "weight[" α "," a "]" => wholePeriodCanonicalNormalization b v T *
  ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) a.2.2)

/-- The held section uses the raw physical measures of the retained strata. -/
def warmTransportReservedHeldSectionMeasure (q : ℝ) (sites : Set X) (a : B) :
    ∀ i : J[a], Measure (H[a] i)
  | .inl i => sectionLaw q a (.inl i)
  | .inr (.inl i) => sectionLaw q a (.inr (.inl i))
  | .inr (.inr i) => deletionSigmaEnvironment (fun _ ↦ 1)
      ((st[a]).warmTransportHeldFibreMeasure (tag[a,i]) r sites (physical q a i))

local notation "heldSection" => warmTransportReservedHeldSectionMeasure b T k v r reg clearance cap visitors

def warmTransportReservedHeldBranchMeasure (q : ℝ) (sites : Set X) (a : B) :
    Measure (WarmTransportReservedHeldBranch b T k a) :=
  deletionSigmaEnvironment (fun _ ↦ 1) (heldSection q sites a)

local notation "heldBranch" => warmTransportReservedHeldBranchMeasure b T k v r reg clearance cap visitors

def warmTransportReservedHeldEnvironmentMeasure (α q : ℝ) (sites : Set X) : Measure Target :=
  deletionSigmaEnvironment (fun a ↦ weight[α,a]) (heldBranch q sites)

local notation "heldGlobal" => warmTransportReservedHeldEnvironmentMeasure b T k v r reg clearance cap visitors

theorem map_warmTransportReservedHeldSectionRead (q : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites) (a : B) (i : J[a]) :
    (sectionLaw q a i).map (read r sites a i) = heldSection q sites a i := by
  rcases i with i | i | i
  · exact Measure.map_id
  · exact Measure.map_id
  · exact ((st[a]).measurePreserving_warmTransportHeldRefinement (tag[a,i]) r hSites (physical q a i)).map_eq

theorem map_warmTransportReservedHeldBranchRead (q : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites) (a : B) :
    (branchLaw q a).map (warmTransportReservedHeldBranchRead b T k r sites a) = heldBranch q sites a := by
  unfold warmTransportReservedBranchMeasure warmTransportReservedHeldBranchRead
  rw [map_deletionSigmaEnvironment_fibres _ _ _
    (measurable_warmTransportReservedHeldSectionRead b T k r hSites a)]
  unfold warmTransportReservedHeldBranchMeasure
  congr 1
  exact funext (map_warmTransportReservedHeldSectionRead b T k v r reg clearance cap visitors q hSites a)

/-- The original canonical weights carry over to the pushforward on held records. -/
theorem map_warmTransportReservedHeldRead (α q : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites) :
    (globalLaw α q).map (warmTransportReservedHeldRead b T k r sites) = heldGlobal α q sites := by
  unfold warmTransportReservedEnvironmentMeasure warmTransportReservedHeldRead
  rw [map_deletionSigmaEnvironment_fibres _ _ _
    (measurable_warmTransportReservedHeldBranchRead b T k r hSites)]
  unfold warmTransportReservedHeldEnvironmentMeasure
  congr 1
  exact funext (map_warmTransportReservedHeldBranchRead b T k v r reg clearance cap visitors q hSites)

theorem map_warmTransportReservedHeldRead_reserveEnvironment (α q : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites) :
    (warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q).map
      (warmTransportReservedHeldRead b T k r sites ∘ warmTransportReserveEnvironment b T k) =
        heldGlobal α q sites := by
  rw [← Measure.map_map (measurable_warmTransportReservedHeldRead b T k r hSites)
    (measurable_warmTransportReserveEnvironment b T k),
    map_warmTransportReserveEnvironment,
    map_warmTransportReservedHeldRead b T k v r reg clearance cap visitors α q hSites]

/-- The held law keeps the probability normalization of the original physical law. -/
theorem isProbabilityMeasure_warmTransportReservedHeldEnvironmentMeasure (α q : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites)
    (hProb : IsProbabilityMeasure (warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q)) :
    IsProbabilityMeasure (heldGlobal α q sites) := by
  rw [← map_warmTransportReservedHeldRead_reserveEnvironment b T k v r reg clearance cap visitors α q hSites]
  exact (Measure.isProbabilityMeasure_map_iff ((measurable_warmTransportReservedHeldRead b T k r hSites).comp
    (measurable_warmTransportReserveEnvironment b T k)).aemeasurable).mpr hProb

theorem warmTransportReservedHeldSectionMeasure_univ (q : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites) (a : B) (i : J[a]) :
    heldSection q sites a i univ = sectionLaw q a i univ := by
  rw [← map_warmTransportReservedHeldSectionRead b T k v r reg clearance cap visitors q hSites a i,
    Measure.map_apply (measurable_warmTransportReservedHeldSectionRead b T k r hSites a i) MeasurableSet.univ,
    preimage_univ]

theorem warmTransportReservedHeldEnvironmentMeasure_univ (α q : ℝ) {sites : Set X}
    (hSites : MeasurableSet sites) :
    heldGlobal α q sites univ = ∑ a : B, weight[α,a] * ∑ i : J[a], sectionLaw q a i univ := by
  rw [warmTransportReservedHeldEnvironmentMeasure, deletionSigmaEnvironment_univ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [warmTransportReservedHeldBranchMeasure, deletionSigmaEnvironment_univ]
  simp only [one_mul, warmTransportReservedHeldSectionMeasure_univ b T k v r reg clearance cap visitors q hSites]

/-- The held marginal is carried by the retained-set event of its own stratum. -/
theorem ae_mem_warmTransportReservedHeldFibreMeasure {sites : Set X} (hSites : MeasurableSet sites)
    (a : B) (i : WarmTransportReservedSelection b T k a)
    (j : (st[a]).WarmTransportNonemptyRetainedIndex (tag[a,i]))
    (P : Measure ((st[a]).PhysicalFreezeBranchRecord (tag[a,i]).frozen)) :
    let t := tag[a,i]
    let order := (st[a]).warmTransportRefinementOrder t j
    let hRoot := (st[a]).warmTransportRefinementOrder_noRoot t j
    ∀ᵐ h ∂((st[a]).warmTransportHeldFibreMeasure t r sites P (some j)),
      h ∈ (st[a]).warmTransportClosedRetainedHeldEvent t order hRoot r sites := by
  intro t order hRoot
  have hEvent := (st[a]).measurableSet_warmTransportClosedRetainedHeldEvent t order hRoot r sites hSites
  rw [OpenArmWholePeriodStitch.warmTransportHeldFibreMeasure, deletionRefinedFibreMeasure]
  apply (ae_map_iff ((st[a]).measurable_warmTransportHeldRefinementRead t (some j)).aemeasurable hEvent).mpr
  filter_upwards [ae_restrict_mem ((st[a]).measurableSet_warmTransportHeldRefinementCell t r hSites (some j))] with z hz
  change z ∈ {z | (st[a]).warmTransportHeldRefinementCell t r sites z = some j} at hz
  rw [(st[a]).warmTransportHeldRefinementCell_eq_some t r sites j] at hz
  have hz' : z ∈ {z | (st[a]).warmTransportRetainedMovingSet t r sites z.1.1 =
      deletionOrderedRouteSupport order} := by
    rw [(st[a]).warmTransportRefinementOrder_support t j]
    exact hz
  rw [(st[a]).preimage_warmTransportClosedRetainedHeldEvent t order hRoot r sites] at hz'
  exact hz'

/-- Restoring the unweighted section mass before or after taking its held
marginal gives the same measure, including after applying the canonical weight. -/
theorem warmTransportReservedHeldFibreMeasure_normalization (α : ℝ) {q : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1) (sites : Set X) (a : B)
    (i : WarmTransportReservedSelection b T k a) (hPos : physical q a i univ ≠ 0)
    (j : Option ((st[a]).WarmTransportNonemptyRetainedIndex (tag[a,i]))) :
    let mass := physical q a i univ
    let ν := mass⁻¹ • physical q a i
    let fibre := (st[a]).warmTransportHeldFibreMeasure (tag[a,i]) r sites
    IsProbabilityMeasure ν ∧ mass • fibre ν j = fibre (physical q a i) j ∧
      (weight[α,a] * mass) • fibre ν j = weight[α,a] • fibre (physical q a i) j := by
  intro mass ν fibre
  let _ := isFiniteMeasure_warmTransportReservedPhysicalBranch b T k v r reg clearance cap visitors hq hq₁ a i
  obtain ⟨hProb, hRaw, _⟩ := warmTransportReservedPhysicalBranch_normalization b T k v r reg clearance cap visitors
    α q a i hPos (measure_ne_top _ _)
  have hComm : mass • fibre ν j = fibre (mass • ν) j := by
    unfold fibre OpenArmWholePeriodStitch.warmTransportHeldFibreMeasure deletionRefinedFibreMeasure
    simp only [Measure.restrict_smul,
      Measure.map_smul _ ((st[a]).measurable_warmTransportHeldRefinementRead (tag[a,i]) j).aemeasurable]
  have hFibre : mass • fibre ν j = fibre (physical q a i) j := hComm.trans (congrArg (fun P ↦ fibre P j) hRaw)
  exact ⟨hProb, hFibre, by rw [← smul_smul, hFibre]⟩

/-- The ordered coordinates on a nonempty stratum disintegrate against the
held marginal of the actual normalized reserved physical section. -/
theorem exists_markov_warmTransportReservedHeldFibreMeasure {q : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1) {sites : Set X} (hSites : MeasurableSet sites) (a : B)
    (i : WarmTransportReservedSelection b T k a) (j : (st[a]).WarmTransportNonemptyRetainedIndex (tag[a,i])) :
    let P := (physical q a i univ)⁻¹ • physical q a i
    let μ := (st[a]).warmTransportHeldFibreMeasure (tag[a,i]) r sites P (some j)
    let order := (st[a]).warmTransportRefinementOrder (tag[a,i]) j
    let hRoot := (st[a]).warmTransportRefinementOrder_noRoot (tag[a,i]) j
    let ρ := Measure.pi (fun _ : Fin (j.val.card - 1 + 1) ↦ (volume : Measure X))
    let w := (st[a]).warmTransportOrderedClosedRouteWeight (tag[a,i]) order hRoot v r reg clearance cap visitors
      ((st[a]).canonicalFreezeFill (tag[a,i]).root) q
    ∃ κ : Kernel ((st[a]).WarmTransportRefinedHeld (tag[a,i]) (some j)) (Fin (j.val.card - 1 + 1) → X),
      IsMarkovKernel κ ∧ (κ =ᵐ[μ] deletionExteriorConditional ρ w) ∧
      (P.restrict ((st[a]).warmTransportClosedRetainedStratum (tag[a,i]) r sites j.val)).map
        ((st[a]).warmTransportOrderedClosedRoute (tag[a,i]) order hRoot) = μ ⊗ₘ κ :=
  (st[a]).exists_markov_warmTransportHeldFibreMeasure (tag[a,i]) v r reg clearance cap visitors
    ((st[a]).canonicalFreezeFill (tag[a,i]).root) hSites hq hq₁ j

end
end BoseEinstein
