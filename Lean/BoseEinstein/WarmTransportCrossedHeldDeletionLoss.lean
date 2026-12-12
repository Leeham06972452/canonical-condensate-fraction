import BoseEinstein.WarmTransportCrossedHeldDeletion
import BoseEinstein.WarmTransportCrossedTerminalLabelMeasure
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

/-! The single reserved mark in the canonical held-endpoint deletion law. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k m : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "D" => p.recorded
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "Names" => CanonicalFreeMarks D ≃ In
local notation "rootName" => p.warmTransportOriginalFreeRoot
local notation "names[" i "]" => {n : Names // n rootName = i}
local notation "s" => p.stitch
local notation "t" => p.tag
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k s t
local notation "Y" => (s).RootRemovedFreezeRecord F (t).root

/-- The original-name multiplicity of a physical distinguished label. -/
def warmTransportCrossedTerminalNameCount (i : In) : ℝ≥0∞ :=
  (Fintype.card names[i] : ℝ≥0∞)

theorem warmTransportCrossedTerminalNameCount_eq (i j : In) :
    p.warmTransportCrossedTerminalNameCount i = p.warmTransportCrossedTerminalNameCount j := by
  let e : names[i] ≃ names[j] :=
    { toFun := fun n ↦ ⟨n.val.trans (Equiv.swap i j), by simp [n.property]⟩
      invFun := fun n ↦ ⟨n.val.trans (Equiv.swap i j), by simp [n.property]⟩
      left_inv := fun n ↦ Subtype.ext (Equiv.ext fun x ↦ by simp)
      right_inv := fun n ↦ Subtype.ext (Equiv.ext fun x ↦ by simp) }
  unfold warmTransportCrossedTerminalNameCount
  exact congrArg Nat.cast (Fintype.card_congr e)

variable (cross : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1 ≃
    CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.2.1)

local notation "a" => (p.warmTransportCrossedOrbitRepresentative cross).1
local notation "c" => (p.warmTransportCrossedOrbitRepresentative cross).2
local notation "st" => p.crossedStitch a c
local notation "active" => p.warmTransportCrossedFreeMark a c
local notation "C" => (st).PhysicalFreezeBranchRecord F
local notation "hit[" r "," home "," U "," i "]" => p.warmTransportCrossedPhysicalTerminalEvent a c i r home U
local notation "κName" => p.warmTransportCrossedEndpointNameKernel cross
local notation "nameCount" => p.warmTransportCrossedTerminalNameCount

/-- The exact crossed terminal deletion measure on the supplied closed law.
The source may already be restricted to a retained stratum. -/
def warmTransportCrossedTerminalDeletionOn (P : Measure C) (r : ℝ) (home U : Set X) : Measure Y :=
  ∑ i : In, nameCount i • (κName i ∘ₘ P.restrict (hit[r,home,U,i]))

theorem warmTransportCrossedTerminalDeletionOn_selected (v : Interaction) (r reg clearance : ℝ)
    (cap visitors : ℕ) (q : ℝ) (home U : Set X) :
    p.warmTransportCrossedTerminalDeletionOn cross
      (wholePeriodCanonicalTerminalSelectedRecord v r reg clearance cap visitors p a c q) r home U =
    p.warmTransportCrossedTerminalLabelMeasure v r reg clearance cap visitors q home U cross :=
  rfl

variable (route : Fin (m + 1) ↪ CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1)
  (j : CanonicalAvailableAnchors (@WholePeriodCanonicalRawBranch.recorded b T k p) p.1) (hj : j ∉ Set.range route)

local notation "tag" => p.warmTransportCrossedAuxiliaryTag a c j
local notation "mark" => route.trans active
local notation "hRoot" => p.warmTransportCrossedAuxiliaryTag_notMem a c route j hj
local notation "hFrozen" => (p.warmTransportCrossedRouteSupport a c route).1
local notation "Held" => (st).WarmTransportOrderedHeld tag mark hRoot
local notation "Pos" => Fin (m + 1) → X
local notation "E" => (st).warmTransportOrderedClosedRoute tag mark hRoot
local notation "retain" => (st).warmTransportRetainedMovingSet tag
local notation "S[" r "," sites "]" => {z : C | retain r sites z.1.1 = deletionOrderedRouteSupport mark}
local notation "labels" => (st).warmTransportOrderedHomeLabels tag mark hRoot hFrozen

private theorem warmTransportCrossed_terminal_mem_range (r : ℝ) {home sites U : Set X} (hSubset : home ⊆ sites)
    (i : In) (hi : i ≠ j) (z : C) (hz : z ∈ S[r,sites])
    (hzHit : z ∈ hit[r,home,U,i]) : i ∈ Set.range route := by
  let f := p.warmTransportCrossedFreeMark_unfrozen a c i
  let u (d : Fin 2) : RemainingArm F := ⟨(active i, d), f⟩
  have hAnchor : (st).observedFreezeAnchor F z.1.1 (u 0) ∈ home :=
    hzHit.2.1
  have hNear : torusDistance b.side ((st).observedFreezeAnchor F z.1.1 (u 0))
      ((st).observedFreezeAnchor F z.1.1 (u 1)) ≤ r :=
    hzHit.2.2
  have hr : active i ≠ (tag).root := fun he ↦ hi ((active).injective he)
  have hs (d : Fin 2) : (tag).selection (u d) = false := by
    cases h : (tag).selection (u d)
    · rfl
    · exact (p.warmTransportCrossedFreeMark_not_selected a c i (u d) h rfl).elim
  have hMem : active i ∈ retain r sites z.1.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hr, hs, hSubset hAnchor, hNear⟩
  change retain r sites z.1.1 = deletionOrderedRouteSupport mark at hz
  rw [hz] at hMem
  obtain ⟨l, _, hl⟩ := Finset.mem_map.mp hMem
  exact ⟨l, (active).injective hl⟩

/-- The omitted measure is exactly the terminal deletion at the one
reserved physical root. Its mass is bounded by one mark per closed record. -/
theorem warmTransportCrossedReservedDeletionMass_le
    (P : Measure C) (r : ℝ) (home U : Set X) (d : ℝ) :
    (ENNReal.ofReal d⁻¹ • (nameCount j • (κName j ∘ₘ P.restrict (hit[r,home,U,j])))) univ ≤
      ENNReal.ofReal d⁻¹ * nameCount j * P univ := by
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
  simp only [measure_univ, lintegral_one, Measure.restrict_apply_univ]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) bot_le

/-- Adding the reserved terminal deletion costs at most one mark per record
in total variation, with the same normalization as the deletion law. -/
theorem warmTransportCrossedReservedDeletion_totalVariation_le
    (P : Measure C) [IsFiniteMeasure P] (M : Measure Y) [IsFiniteMeasure M]
    (r : ℝ) (home U : Set X) (d : ℝ) :
    let R := ENNReal.ofReal d⁻¹ • (nameCount j • (κName j ∘ₘ P.restrict (hit[r,home,U,j])))
    ∃ (hR : IsFiniteMeasure R),
      letI := hR
      ((M + R).toSignedMeasure - M.toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal d⁻¹ * nameCount j * P univ := by
  intro R
  have hMass := p.warmTransportCrossedReservedDeletionMass_le cross j P r home U d
  have hFin : IsFiniteMeasure R := ⟨hMass.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top _)) (measure_lt_top P univ))⟩
  let _ : IsFiniteMeasure R := hFin
  refine ⟨hFin, ?_⟩
  have hSigned : (M + R).toSignedMeasure - M.toSignedMeasure = R.toSignedMeasure := by
    rw [Measure.toSignedMeasure_add]
    abel
  rw [hSigned, SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
  exact hMass

set_option maxHeartbeats 2900000 in
/-- The original canonical terminal deletion on a retained stratum is
the held sampler law plus the contribution at its one reserved root,
with both terms carrying the exact original-name multiplicity. -/
theorem warmTransportCrossedTerminalDeletionOn_eq_held_add_reserved
    (P : Measure C) (ν : Measure Held) [IsFiniteMeasure ν] (κ : Kernel Held Pos) [IsMarkovKernel κ]
    (r : ℝ) (home sites U : Set X) (hSubset : home ⊆ sites) (hHome : MeasurableSet home)
    (hSites : MeasurableSet sites) (hU : MeasurableSet U)
    (hSplit : (P.restrict S[r,sites]).map E = ν ⊗ₘ κ) {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal d⁻¹ • p.warmTransportCrossedTerminalDeletionOn cross (P.restrict S[r,sites]) r home U =
      nameCount j • (p.warmTransportCrossedHeldEndpointSampler cross route j hj κ home U hHome hU d ∘ₘ
        ν.withDensity (fun e ↦ ENNReal.ofReal
          ((∑ i ∈ labels home e, (κ e).real {u | u i ∈ U}) / d))) +
      ENNReal.ofReal d⁻¹ • (nameCount j • (κName j ∘ₘ (P.restrict S[r,sites]).restrict (hit[r,home,U,j]))) := by
  let R := P.restrict S[r,sites]
  let L (i : In) := nameCount i • (κName i ∘ₘ R.restrict (hit[r,home,U,i]))
  let Q := (Finset.univ : Finset (Fin (m + 1))).map route
  have hQ : Q ⊆ (Finset.univ : Finset In).erase j := by
    intro i hi
    obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_erase.mpr ⟨fun he ↦ hj ⟨l, he⟩, Finset.mem_univ _⟩
  have hZero (i : In) (hi : i ∈ (Finset.univ : Finset In).erase j) (hiQ : i ∉ Q) : L i = 0 := by
    have hEmpty : hit[r,home,U,i] ∩ S[r,sites] = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hHit, hStrat⟩
      obtain ⟨l, hl⟩ := p.warmTransportCrossed_terminal_mem_range cross route j r hSubset i
        (Finset.ne_of_mem_erase hi) z hStrat hHit
      exact hiQ (Finset.mem_map.mpr ⟨l, Finset.mem_univ _, hl⟩)
    have hHit := p.measurableSet_warmTransportCrossedPhysicalTerminalEvent a c i r home U hHome hU
    simp only [L, R, Measure.restrict_restrict hHit, hEmpty, Measure.restrict_empty,
      Measure.bind_zero_left, smul_zero]
  have hSum : (∑ i : In, L i) = (∑ i : Fin (m + 1), L (route i)) + L j := by
    rw [← Finset.sum_erase_add _ L (Finset.mem_univ j),
      ← Finset.sum_subset hQ (fun i hi hiQ ↦ hZero i hi hiQ)]
    rw [Finset.sum_map]
  change ENNReal.ofReal d⁻¹ • (∑ i : In, L i) = _
  rw [hSum, smul_add, p.warmTransportCrossedHeldEndpointSampler_bind cross route j hj P ν κ
    r home sites U hHome hSites hU hSplit hd, Finset.smul_sum, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ENNReal.ofReal d⁻¹ • (nameCount (route i) •
      (κName (route i) ∘ₘ R.restrict (hit[r,home,U,route i]))) =
    nameCount j • (ENNReal.ofReal d⁻¹ • (κName (route i) ∘ₘ R.restrict (hit[r,home,U,route i])))
  erw [p.warmTransportCrossedTerminalNameCount_eq (route i) j, smul_smul, smul_smul, mul_comm]

end
end BoseEinstein.WholePeriodCanonicalRawBranch
