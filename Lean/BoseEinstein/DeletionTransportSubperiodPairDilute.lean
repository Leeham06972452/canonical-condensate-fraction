import BoseEinstein.DeletionTransportSubperiodArmRegularity
import BoseEinstein.DeletionTransportSplitCutoffMesh

/-! # Pin buffers and dilute contact estimates on recorded subperiod fibres -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set OpenArmFreezeContext CanonicalSubperiodPair
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open scoped ENNReal

noncomputable section

def subperiodBufferPin (a : Bool) : Time := if a then 1 else 0

def subperiodBufferPosition {L : SideLength} (p : LabelledEndpoints ⟨1, L⟩) (a : Bool) : Torus L :=
  if a then p.2 0 else p.1 0

private theorem canonicalSubperiodMutualTimes_overlap_diag (r : ℝ) {n : ℤ} {s : Time × Time}
    (h : s ∈ (canonicalSubperiodMutualTimes r).overlap n) : s.1 = s.2 := by
  unfold canonicalSubperiodMutualTimes OpenArmCutInterval.comparisonTimes at h
  change s ∈ OpenArmCutInterval.overlap _ _ n at h
  unfold OpenArmCutInterval.overlap at h
  split at h
  · apply Subtype.ext
    have hh := congrArg (fun t : Time ↦ (t : ℝ)) (Set.mem_ofPred_eq.mp h)
    change 0 + (1 - 0) * (s.1 : ℝ) = 0 + (1 - 0) * (s.2 : ℝ) at hh
    simpa using hh
  · exact h.elim

set_option maxHeartbeats 1900000 in
/-- The survivor tests furnish the oscillation bounds, and free-law
domination supplies the actual pins. A finite diagonal mesh of the
complement of the pin buffers then gives the dilute pair-loss bound. -/
theorem integral_canonicalSubperiodPair_deficit_le_dilute {b : Box} {Ω J : Type*}
    [MeasurableSpace Ω] [Fintype J]
    (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (v : Interaction) (ht : 0 < D.duration) (hu : 0 < D.u)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : CanonicalSubperiodLift b) (k : Edge τ σ F)
    (z : RemainingArm F → Ω × (FrozenArm F → CanonicalSubperiodLift b))
    (ν : RemainingArm F → Measure (CanonicalSubperiodLift b)) [∀ i, IsProbabilityMeasure (ν i)]
    (pin : RemainingArm F → LabelledEndpoints ⟨1, b.side⟩)
    (hDist : torusDistance b.side (observedAnchor D τ σ F (z (left τ σ F k)).1 (left τ σ F k))
      (observedAnchor D τ σ F (z (right τ σ F k)).1 (right τ σ F k)) ≤ 21 * D.r)
    (hSide : 2 * (31 * D.r) ≤ b.side.val / 2)
    (q : J → Time) {B gap : ℝ} (hCount : (Fintype.card J : ℝ) ≤ B * D.u ^ (-(7 / 4) : ℝ))
    (hVar : ∀ j, D.u ^ (1 / 4 : ℝ) ≤ (legVariance D.duration (q j) : ℝ))
    (hRange : confinementRange v ≤ D.u ^ (4 / 5 : ℝ))
    (hSep : confinementRange v + 2 * (D.u ^ (1 / 16 : ℝ) / 10) < gap) :
    let l := left τ σ F k
    let j := right τ σ F k
    let read (a : CanonicalSubperiodLift b) := openArmPinnedSamplePath b.side D.duration a.2
    (∀ i : ends τ σ F k, (ν i).map read ≤
      (2 : ℝ≥0∞) • freePinnedPathLaw ⟨1, b.side⟩ D.duration (pin i)) →
    (∀ i : ends τ σ F k, ∀ᵐ a ∂ν i, FitsAnchor D τ σ F (z i).1 i a ∧
      a ∈ (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill (z i) i) →
    (∀ s : Time,
      (∃ a c, |(s : ℝ) - (subperiodBufferPin a : ℝ)| ≤ D.u ^ (1 / 4 : ℝ) / D.duration ∧
        |(s : ℝ) - (subperiodBufferPin c : ℝ)| ≤ D.u ^ (1 / 4 : ℝ) / D.duration ∧
        gap ≤ torusDistance b.side (subperiodBufferPosition (pin l) a) (subperiodBufferPosition (pin j) c)) ∨
      ∃ m, |(s : ℝ) - (q m : ℝ)| ≤ D.u ^ (7 / 4 : ℝ) / D.duration) →
    (∫ a, deficit τ σ F v D.duration k (fun i ↦ a i.val) ∂Measure.pi ν) ≤
      (2 * B * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * D.u ^ (11 / 40 : ℝ) := by
  intro l j read hDom hAllowed hMesh
  let A (i : RemainingArm F) := observedAnchor D τ σ F (z i).1 i
  let regular (i : RemainingArm F) :=
    deletionArmPhysicalGood b.side (A i) D.duration D.r D.u
  let good (i : RemainingArm F) : Set (ConfigurationPath 1 b.side) :=
    (fun γ ↦ (pin i, γ)) ⁻¹' regular i ∩ {γ | (γ 0, γ 1) = pin i}
  have hP (i : RemainingArm F) : MeasurableSet {γ : ConfigurationPath 1 b.side | (γ 0, γ 1) = pin i} :=
    (isClosed_eq ((continuous_eval_const (0 : Time)).prodMk (continuous_eval_const (1 : Time)))
      continuous_const).measurableSet
  have hRead : Measurable read := (measurable_openArmPinnedSamplePath b.side D.duration).comp measurable_snd
  have hGood (i : RemainingArm F) : MeasurableSet (good i) :=
    ((measurableSet_deletionArmPhysicalGood b.side (A i) D.duration D.r D.u).preimage
      measurable_prodMk_left).inter (hP i)
  have hGoodAE (i : ends τ σ F k) : ∀ᵐ a ∂ν i,
      read a ∈ good i ∧ read a ∈ deletionArmConfined b.side (A i) (10 * D.r) := by
    have hPin : ∀ᵐ γ ∂(ν i).map read, (γ 0, γ 1) = pin i :=
      (Measure.absolutelyContinuous_of_le (hDom i)).ae_le (Measure.ae_smul_measure
        (freePinnedPathLaw_endpoints_ae ⟨1, b.side⟩ D.duration (pin i)) _)
    have hPin' := (ae_map_iff hRead.aemeasurable (hP i)).mp hPin
    filter_upwards [hAllowed i, hPin'] with a ha hp
    have hR := projected_mem_physicalGood_of_allowed D τ σ F baseline fill ht (z i).1 (z i).2 i a
      ha.1 ha.2 (pin i)
    exact ⟨⟨hR, hp⟩, hR.1⟩
  let step := D.u ^ (7 / 4 : ℝ) / D.duration
  let buffer := D.u ^ (1 / 4 : ℝ) / D.duration
  let δ := confinementRange v + 2 * D.u ^ (4 / 5 : ℝ)
  have hδ : 0 ≤ δ := add_nonneg (confinementRange_pos v).le (by positivity)
  let times := canonicalSubperiodMutualTimes D.duration
  have hQ (i : RemainingArm F) (γ : ConfigurationPath 1 b.side) (hγ : γ ∈ good i) (a : Bool) (s : Time)
      (hs : |(s : ℝ) - (subperiodBufferPin a : ℝ)| ≤ buffer) :
      torusDistance b.side (subperiodBufferPosition (pin i) a) (γ s 0) ≤ D.u ^ (1 / 16 : ℝ) / 10 := by
    have hp : γ (subperiodBufferPin a) 0 = subperiodBufferPosition (pin i) a := by
      cases a
      · exact congrFun (congrArg Prod.fst hγ.2) 0
      · exact congrFun (congrArg Prod.snd hγ.2) 0
    rw [← hp, torusDistance_comm]
    exact hγ.1.2.1 s (subperiodBufferPin a) (by
      rw [mul_comm]
      exact (le_div_iff₀ ht).mp hs)
  have hStep (i : RemainingArm F) (γ : ConfigurationPath 1 b.side) (hγ : γ ∈ good i) (s w : Time)
      (hs : |(s : ℝ) - (w : ℝ)| ≤ step) :
      torusDistance b.side (γ w 0) (γ s 0) ≤ D.u ^ (4 / 5 : ℝ) := by
    rw [torusDistance_comm]
    exact hγ.1.2.2 s w (by
      rw [mul_comm]
      exact (le_div_iff₀ ht).mp hs)
  have hCover := openArmCanonicalContact_subset_mutualMesh b.side times (fun m ↦ (q m, q m))
    (good l) (good j) subperiodBufferPin subperiodBufferPin (subperiodBufferPosition (pin l))
    (subperiodBufferPosition (pin j))
    (buffer₁ := buffer) (buffer₂ := buffer) (step₁ := step) (step₂ := step) hSep
    (by
      intro n s hs
      rcases s with ⟨s, w⟩
      have hw : s = w := canonicalSubperiodMutualTimes_overlap_diag D.duration hs
      subst w
      obtain h | ⟨m, hm⟩ := hMesh s
      · exact Or.inl h
      · exact Or.inr ⟨m, hm, hm⟩)
    (hQ l) (fun γ hγ a s hs ↦ by simpa only [torusDistance_comm] using hQ j γ hγ a s hs)
    (hStep l) (fun γ hγ s w hs ↦ by simpa only [torusDistance_comm] using hStep j γ hγ s w hs)
  refine (integral_canonicalSubperiodPair_deficit_le_of_projected b v ht τ σ F D.r k ν pin A hDist
    hSide good hGood hDom hGoodAE (fun m ↦ (q m, q m)) hδ (Real.rpow_pos_of_pos hu _)
    (fun m ↦ Or.inl (hVar m)) hCover).trans ?_
  have hR : δ ≤ 3 * D.u ^ (4 / 5 : ℝ) := by linarith only [hRange]
  simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using
    deletionMutualArmMeshCost_le_dilute hu hδ (Nat.cast_nonneg (Fintype.card J)) hR hCount


section ActualModels

variable (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Arm" => CanonicalSubperiodLift b
local notation "closedData" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "density" => canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F radius
  regularity clearance anchorCap visitorCap baseline fill
local notation "accepted" => canonicalSubperiodAcceptedArmKernel b v hr τ σ Finset.univ F radius
  regularity clearance anchorCap visitorCap baseline fill
local notation "cutModel" => canonicalSubperiodCutoffEndpointModel b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1500000 in
/-- Dilute bound for an actual closed cutoff edge, using the measured
pins and the regularity of the actual accepted lifted arms. -/
theorem integral_canonicalSubperiodCutoffEndpointModel_deficit_le_dilute {J : Type*} [Fintype J]
    (e : SubperiodFrozenMarkExterior b F) (u : UnfrozenMarkPositions b F)
    (k : Edge τ σ F) (hk : k ∈ (cutModel e).edges)
    (hSide : 2 * (31 * radius) ≤ b.side.val / 2) (hu : 0 < regularity)
    (q : J → Time) {B gap : ℝ} (hCount : (Fintype.card J : ℝ) ≤ B * regularity ^ (-(7 / 4) : ℝ))
    (hVar : ∀ j, regularity ^ (1 / 4 : ℝ) ≤ (legVariance r (q j) : ℝ))
    (hRange : confinementRange v ≤ regularity ^ (4 / 5 : ℝ))
    (hSep : confinementRange v + 2 * (regularity ^ (1 / 16 : ℝ) / 10) < gap) :
    let l := left τ σ F k
    let j := right τ σ F k
    let p (i : RemainingArm F) := (e, u (canonicalSubperiodRemainingPair b F i))
    let z (i : RemainingArm F) := canonicalSubperiodArmRecord b F (p i)
    let pin (i : RemainingArm F) := subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ)
      i.val (z i).1
    (∀ i : ends τ σ F k, canonicalSubperiodArmHeat b r τ σ e.1.1 i.val.val (p i).2 *
      (2 : ℝ≥0∞)⁻¹ ≤ density i (p i)) →
    (∀ s : Time,
      (∃ a c, |(s : ℝ) - (subperiodBufferPin a : ℝ)| ≤ regularity ^ (1 / 4 : ℝ) / r ∧
        |(s : ℝ) - (subperiodBufferPin c : ℝ)| ≤ regularity ^ (1 / 4 : ℝ) / r ∧
        gap ≤ torusDistance b.side (subperiodBufferPosition (pin l) a) (subperiodBufferPosition (pin j) c)) ∨
      ∃ m, |(s : ℝ) - (q m : ℝ)| ≤ regularity ^ (7 / 4 : ℝ) / r) →
    (∫ a, deficit τ σ F v r k (fun i ↦ a i.val) ∂(cutModel e).sample u) ≤
      (2 * B * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * regularity ^ (11 / 40 : ℝ) := by
  intro l j p z pin hFraction hMesh
  let D := closedData
  let ν (i : RemainingArm F) := accepted i (p i)
  have (i : RemainingArm F) : IsProbabilityMeasure (ν i) := inferInstanceAs
    (IsProbabilityMeasure (accepted i (p i)))
  have hDist : torusDistance b.side (observedAnchor D τ σ F (z l).1 l)
      (observedAnchor D τ σ F (z j).1 j) ≤ 21 * radius := by
    change k ∈ cutoffEdges D τ σ F (canonicalSubperiodArmRecord b F (e, 0)).1 at hk
    exact ((mem_cutoffEdges D τ σ F _ k).mp hk).1
  have hSample : (cutModel e).sample u = Measure.pi ν := rfl
  have hDom (i : ends τ σ F k) := canonicalSubperiodAcceptedArm_projected_domination
    b v hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill i (p i) (hFraction i)
  rw [hSample]
  exact integral_canonicalSubperiodPair_deficit_le_dilute D v hr hu τ σ F baseline fill k z ν pin
    hDist hSide q hCount hVar hRange hSep (fun i ↦ (hDom i).1) (fun i ↦ (hDom i).2) hMesh

set_option maxHeartbeats 1500000 in
/-- Dilute bound for an actual split cutoff edge at its observed endpoints. -/
theorem integral_subperiodSplitCutoffEndpointModel_deficit_le_dilute {J : Type*} [Fintype J]
    (root : Fin b.particles) (x y : Torus b.side) (z : SubperiodSplitFrozenArray b root F)
    (hRoot : root ∉ F) (k : Edge τ σ F)
    (hk : k ∈ cutoffEdges (subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap)
      τ σ F z.1)
    (hSide : 2 * (31 * radius) ≤ b.side.val / 2) (hu : 0 < regularity)
    (q : J → Time) {B gap : ℝ} (hCount : (Fintype.card J : ℝ) ≤ B * regularity ^ (-(7 / 4) : ℝ))
    (hVar : ∀ j, regularity ^ (1 / 4 : ℝ) ≤ (legVariance r (q j) : ℝ))
    (hRange : confinementRange v ≤ regularity ^ (4 / 5 : ℝ))
    (hSep : confinementRange v + 2 * (regularity ^ (1 / 16 : ℝ) / 10) < gap) :
    let l := left τ σ F k
    let j := right τ σ F k
    let pin (i : RemainingArm F) := subperiodSplitArmPins b root τ σ x y i.val z.1
    let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
    let M := subperiodSplitEndpointModel b root v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill (cutoffEdges D τ σ F z.1) z
    (∀ i : ends τ σ F k, (2 : ℝ≥0∞)⁻¹ ≤
      subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity clearance
        anchorCap visitorCap baseline Finset.univ fill z i univ) →
    (∀ s : Time,
      (∃ a c, |(s : ℝ) - (subperiodBufferPin a : ℝ)| ≤ regularity ^ (1 / 4 : ℝ) / r ∧
        |(s : ℝ) - (subperiodBufferPin c : ℝ)| ≤ regularity ^ (1 / 4 : ℝ) / r ∧
        gap ≤ torusDistance b.side (subperiodBufferPosition (pin l) a) (subperiodBufferPosition (pin j) c)) ∨
      ∃ m, |(s : ℝ) - (q m : ℝ)| ≤ regularity ^ (7 / 4 : ℝ) / r) →
    (∫ a, deficit τ σ F v r k (fun i ↦ a i.val)
      ∂M.sample (subperiodSplitObservedEndpoints b root F x y z)) ≤
      (2 * B * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3) * regularity ^ (11 / 40 : ℝ) := by
  intro l j pin D M hFraction hMesh
  let ν (i : RemainingArm F) := subperiodSplitAcceptedArmKernel b root v hr τ σ Finset.univ F radius
    regularity clearance anchorCap visitorCap baseline fill i ((x, y), z)
  have (i : RemainingArm F) : IsProbabilityMeasure (ν i) := inferInstanceAs
    (IsProbabilityMeasure (subperiodSplitAcceptedArmKernel b root v hr τ σ Finset.univ F radius
      regularity clearance anchorCap visitorCap baseline fill i ((x, y), z)))
  have hDist : torusDistance b.side (observedAnchor D τ σ F z.1 l)
      (observedAnchor D τ σ F z.1 j) ≤ 21 * radius :=
    ((mem_cutoffEdges D τ σ F z.1 k).mp hk).1
  have hSample : M.sample (subperiodSplitObservedEndpoints b root F x y z) = Measure.pi ν := by
    rw [subperiodSplitEndpointModel_sample b root v hr τ σ Finset.univ F radius regularity clearance
      anchorCap visitorCap baseline fill _ z _ hRoot, subperiodSplitEndpointObservation_observed]
  have hDom (i : ends τ σ F k) := subperiodSplitAcceptedArm_projected_domination
    b root v hr τ σ F radius regularity clearance anchorCap visitorCap baseline fill x y z i (hFraction i)
  rw [hSample]
  exact integral_canonicalSubperiodPair_deficit_le_dilute D v hr hu τ σ F baseline fill k (fun _ ↦ z) ν pin
    hDist hSide q hCount hVar hRange hSep (fun i ↦ (hDom i).1) (fun i ↦ (hDom i).2) hMesh

end ActualModels

end
end BoseEinstein
