import BoseEinstein.OpenArmFreezeHistoryDisintegration
import BoseEinstein.OpenArmFreezeRecordPartition

/-! # Assembling all branches of a weighted freezing law -/

namespace BoseEinstein.OpenArmFreezeContext

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {I A X P V Ω : Type*} [Fintype I] [DecidableEq I] [DecidableEq P] [DecidableEq V]
  [MeasurableSpace A] [MeasurableSpace Ω]

/-- The three factors of a path density on a terminal branch. The record
factor includes the exposed paths and the exterior. The one-arm weights
include the bath and self interactions. The joint factor includes the mutual
interactions of the remaining arms. -/
structure FreezeSliceWeights (C : Ω → OpenArmFreezeContext I A X P V) (S F : Finset I)
    (ends : Ω → I → Fin 2 → X) (fill : A) (W : (Ω × ((I × Fin 2) → A)) → ℝ≥0∞) where
  record : (Ω × (FrozenArm F → A)) → ℝ≥0∞
  arm : RemainingArm F → ((Ω × (FrozenArm F → A)) × A) → ℝ≥0∞
  pairWeight : ((Ω × (FrozenArm F → A)) × (RemainingArm F → A)) → ℝ≥0∞
  record_measurable : Measurable record
  arm_measurable : ∀ j, Measurable (arm j)
  arm_le_one : ∀ j p, arm j p ≤ 1
  pair_measurable : Measurable pairWeight
  valid_measurable : MeasurableSet {z : Ω × (FrozenArm F → A) |
    z.2 ∈ (C z.1).recordedSectionValid S F (ends z.1) fill}
  allowed_measurable : ∀ j, MeasurableSet {p : (Ω × (FrozenArm F → A)) × A |
    p.2 ∈ (C p.1.1).recordedSectionArmAllowed S F (ends p.1.1) fill p.1.2 j}
  factorization : ∀ p, terminalArmSet C S ends p = F →
    let z := exposeFrozenArmArray F p
    W p = (∏ j, arm j (z.1, z.2 j)) * (record z.1 * pairWeight z)

namespace FreezeSliceWeights

variable {C : Ω → OpenArmFreezeContext I A X P V} {S F : Finset I} {ends : Ω → I → Fin 2 → X}
  {fill : A} {W : (Ω × ((I × Fin 2) → A)) → ℝ≥0∞}
  (weights : FreezeSliceWeights C S F ends fill W)

/-- The physical density on this branch, in coordinates that expose the
frozen records first and retain the mutual weight of the surviving paths. -/
def sliceLaw (ν : Measure Ω) (κ : (I × Fin 2) → Kernel Ω A) [∀ j, IsMarkovKernel (κ j)] :
    Measure ((Ω × (FrozenArm F → A)) × (RemainingArm F → A)) :=
  let recorded := ν ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ κ j.val)
  let valid := {z : Ω × (FrozenArm F → A) | z.2 ∈ (C z.1).recordedSectionValid S F (ends z.1) fill}
  let live := (openArmProductKernel (fun j : RemainingArm F ↦ κ j.val)).comap Prod.fst measurable_fst
  let survivor := live.withDensity (fun z y ↦
    (univ.pi ((C z.1).recordedSectionArmAllowed S F (ends z.1) fill z.2)).indicator
      (fun a ↦ ∏ j, weights.arm j (z, a j)) y)
  (((recorded.restrict valid).withDensity weights.record) ⊗ₘ survivor).withDensity weights.pairWeight

include weights in
/-- The observed branch event is measurable whenever the frozen record and
the individual path tests are measurable. -/
theorem measurableSet_terminalArmSet_eq (hFS : F ⊆ S) :
    MeasurableSet {p | terminalArmSet C S ends p = F} := by
  let e := exposeFrozenArmArray (Ω := Ω) (A := A) F
  let G : Set (Ω × (FrozenArm F → A)) :=
    {z | z.2 ∈ (C z.1).recordedSectionValid S F (ends z.1) fill}
  let U (j : RemainingArm F) : Set ((Ω × (FrozenArm F → A)) × (RemainingArm F → A)) :=
    (fun p ↦ (p.1, p.2 j)) ⁻¹' {p | p.2 ∈ (C p.1.1).recordedSectionArmAllowed S F (ends p.1.1) fill p.1.2 j}
  have hU (j : RemainingArm F) : MeasurableSet (U j) :=
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) (weights.allowed_measurable j)
  have hEq : {p | terminalArmSet C S ends p = F} = e ⁻¹' ((G ×ˢ univ) ∩ ⋂ j, U j) := by
    ext p
    let b := splitArmArray (A := A) F p.2
    change (C p.1).rules.final S (fun i s ↦ (p.2 (i, s), ends p.1 i s)) = F ↔
      ((p.1, b.1), b.2) ∈ (G ×ˢ univ) ∩ ⋂ j, U j
    rw [← splitArmRecord_splitArmArray F (ends p.1) p.2]
    simpa only [mem_inter_iff, mem_prod, mem_univ, and_true, mem_iInter, U, G, mem_ofPred_eq,
      mem_preimage, mem_univ_pi] using (C p.1).final_splitArmRecord_iff hFS (ends p.1) fill b.1 b.2
  rw [hEq]
  exact e.measurable ((weights.valid_measurable.prod MeasurableSet.univ).inter (MeasurableSet.iInter hU))

theorem map_restrict_terminalArmSet_eq_sliceLaw (hFS : F ⊆ S) (ν : Measure Ω) [SFinite ν]
    (κ : (I × Fin 2) → Kernel Ω A) [∀ j, IsMarkovKernel (κ j)] :
    (((ν ⊗ₘ openArmProductKernel κ).withDensity W).restrict {p | terminalArmSet C S ends p = F}).map
      (exposeFrozenArmArray F) = weights.sliceLaw ν κ :=
  (map_restrict_final_eq_compProd C hFS ends fill ν κ weights.valid_measurable weights.allowed_measurable
    weights.arm weights.arm_measurable weights.arm_le_one).2.2 weights.record_measurable
    weights.pair_measurable (fun p hp ↦ weights.factorization p hp)

end FreezeSliceWeights

/-- Exposing the full random freezing outcome gives the sum of the physical
slice laws. This assembles the conditional cylinders over all terminal sets,
including the empty set and the set with no surviving paths. -/
theorem map_weightedArmLaw_observeFreezeOutcome_eq (C : Ω → OpenArmFreezeContext I A X P V)
    (S : Finset I) (ends : Ω → I → Fin 2 → X) (fill : A)
    (ν : Measure Ω) [SFinite ν] (κ : (I × Fin 2) → Kernel Ω A) [∀ j, IsMarkovKernel (κ j)]
    (W : (Ω × ((I × Fin 2) → A)) → ℝ≥0∞)
    (weights : (F : S.powerset) → FreezeSliceWeights C S F.val ends fill W) :
    ((ν ⊗ₘ openArmProductKernel κ).withDensity W).map (observeFreezeOutcome C S ends) =
      ∑ F : S.powerset, ((weights F).sliceLaw ν κ).map (tagFreezeOutcome S F) :=
  map_observeFreezeOutcome_eq_sum C S ends _
    (fun F ↦ (weights F).measurableSet_terminalArmSet_eq (Finset.mem_powerset.mp F.property))
    (fun F ↦ (weights F).sliceLaw ν κ)
    (fun F ↦ (weights F).map_restrict_terminalArmSet_eq_sliceLaw (Finset.mem_powerset.mp F.property) ν κ)

end
end BoseEinstein.OpenArmFreezeContext
