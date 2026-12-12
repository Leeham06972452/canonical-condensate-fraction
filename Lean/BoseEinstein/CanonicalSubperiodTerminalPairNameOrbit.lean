import BoseEinstein.CanonicalSubperiodTerminalCommonRoutes
import BoseEinstein.OpenArmCanonicalSubperiodFixedPairNames

/-! # Assign original names after choosing the physical deleted pair -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (F : Finset (Fin b.particles)) (s : RemainingArm F → Bool)
  (τ σ : Equiv.Perm (Fin b.particles))

local notation "Pos" => Torus b.side
local notation "I" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "Left" => CanonicalAvailableAnchors D τ
local notation "Right" => CanonicalAvailableAnchors D σ
local notation "Names" => (CanonicalFreeMarks D ≃ Left)
local notation "G" => Obs × (I → Pos)
local notation "Paired" => Obs × ((CanonicalSubperiodRecordedLiveMark b F s → Pos) × (Left → Pos))
local notation "Ω" => SubperiodRemainder b
local notation "Assignments" => canonicalFreeAssignmentPairNames D τ σ

/-- Insert a name bijection while keeping the recorded marks unchanged. -/
def canonicalSubperiodPairInsertNames (a : CanonicalAssignmentFibre D τ) (p : Paired) : G :=
  (p.1, fun j ↦ if h : j.val ∈ D then p.2.1 ⟨j, h⟩ else
    p.2.2 (canonicalFreeAssignmentAnchorNames D τ a ⟨j.val, h⟩))

theorem measurable_canonicalSubperiodPairInsertNames (a : CanonicalAssignmentFibre D τ) :
    Measurable (canonicalSubperiodPairInsertNames b F s τ a) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun j ↦ ?_)
  by_cases h : j.val ∈ D
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply (⟨j, h⟩ : CanonicalSubperiodRecordedLiveMark b F s)).comp
      (measurable_snd.fst : Measurable (fun p : Paired ↦ p.2.1))
  · simp only [dite_eq_right h]
    exact (measurable_pi_apply (canonicalFreeAssignmentAnchorNames D τ a ⟨j.val, h⟩)).comp
      (measurable_snd.snd : Measurable (fun p : Paired ↦ p.2.2))

theorem canonicalSubperiodPairInsertNames_readout (a : CanonicalAssignmentFibre D τ) (p : G) :
    canonicalSubperiodPairInsertNames b F s τ a (canonicalSubperiodPairedPositionReadout b F τ s a p) = p := by
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j.val ∈ D
  · simp [canonicalSubperiodPairInsertNames, canonicalSubperiodPairedPositionReadout]
  · simp [canonicalSubperiodPairInsertNames, canonicalSubperiodPairedPositionReadout]

/-- When the deleted physical label is fixed, the original root is the
free name independently matched to that physical label. -/
def canonicalSubperiodPairNamedRoot (n : Names) (j : Left) : I :=
  ⟨(n.symm j).val, fun h ↦ (n.symm j).property (subset_subperiodSplitRecordedMarkSet b F s h)⟩

/-- The named remainder under a pairing and a name bijection. The input
has physical pair coordinates, and only the chosen pair is erased. -/
def canonicalSubperiodPairNamedErase (π : Left ≃ Right) (n : Names) (j : Left) (p : Paired) : Ω :=
  let a := (Assignments).symm (π, n)
  subperiodCommonLabelErase b F s a.1.val a.2.val
    (canonicalSubperiodPairNamedRoot b F s τ n j) (n.symm j).property
    (canonicalSubperiodPairInsertNames b F s τ a.1 p)

theorem measurable_canonicalSubperiodPairNamedErase (π : Left ≃ Right) (n : Names) (j : Left) :
    Measurable (canonicalSubperiodPairNamedErase b F s τ σ π n j) :=
  (measurable_subperiodCommonLabelErase b F s _ _
    (canonicalSubperiodPairNamedRoot b F s τ n j) (n.symm j).property).comp
    (measurable_canonicalSubperiodPairInsertNames b F s τ ((Assignments).symm (π, n)).1)

theorem canonicalSubperiodPairNamedErase_readout (π : Left ≃ Right) (n : Names) (j : Left) (p : G) :
    let a := (Assignments).symm (π, n)
    canonicalSubperiodPairNamedErase b F s τ σ π n j
      (canonicalSubperiodPairedPositionReadout b F τ s a.1 p) =
      subperiodCommonLabelErase b F s a.1.val a.2.val
        (canonicalSubperiodPairNamedRoot b F s τ n j) (n.symm j).property p := by
  intro a
  exact congrArg (subperiodCommonLabelErase b F s a.1.val a.2.val
    (canonicalSubperiodPairNamedRoot b F s τ n j) (n.symm j).property)
    (canonicalSubperiodPairInsertNames_readout b F s τ a.1 p)


variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- At a fixed pairing and physical deleted label, an arbitrary weight in
paired coordinates is carried unchanged through independent uniform
original naming. The resulting measure is exactly the normalized canonical
orbit of tagged deletion readouts. -/
theorem canonicalSubperiodPairNamedErase_uniform
    [MeasurableSpace Names] [MeasurableSingletonClass Names]
    (hl : 0 < l) (q : ℝ) (π : Left ≃ Right) (n₀ : Names) (j : Left)
    (w : Paired → ℝ≥0∞) (hw : Measurable w) :
    let c := (Fintype.card Names : ℝ≥0∞)⁻¹
    let ν := canonicalSubperiodFixedPairEndpointLaw b F τ σ s v l hr radius regularity clearance
      anchorCap visitorCap baseline fill q π n₀
    let erase := fun p : Names × Paired ↦ canonicalSubperiodPairNamedErase b F s τ σ π p.1 j p.2
    (((c • (Measure.count : Measure Names)).prod (ν.withDensity w)).map erase) =
      c • ∑ n : Names,
        let a := (Assignments).symm (π, n)
        let P := canonicalSubperiodClosedSelectionSummand b v l hr a.1.val a.2.val F radius regularity
          clearance anchorCap visitorCap baseline fill q s
        (P.withDensity (w ∘ canonicalSubperiodPairedPositionReadout b F τ s a.1)).map
          (subperiodCommonLabelErase b F s a.1.val a.2.val
            (canonicalSubperiodPairNamedRoot b F s τ n j) (n.symm j).property) := by
  intro c ν erase
  let a (n : Names) := (Assignments).symm (π, n)
  let P (n : Names) := canonicalSubperiodClosedSelectionSummand b v l hr (a n).1.val (a n).2.val F radius
    regularity clearance anchorCap visitorCap baseline fill q s
  let read (n : Names) := canonicalSubperiodPairedPositionReadout b F τ s (a n).1
  have hRead (n : Names) : Measurable (read n) :=
    measurable_canonicalSubperiodPairedPositionReadout b F τ s (a n).1
  have hPair (n : Names) : ((Assignments) (a n)).1 = ((Assignments) (a n₀)).1 := by
    simp only [a, Equiv.apply_symm_apply]
  have hLaw (n : Names) : (P n).map (read n) = ν :=
    map_canonicalSubperiodClosedSelectionSummand_eq_of_fixedPairing b F τ σ s v l hr radius regularity
      clearance anchorCap visitorCap baseline fill hl q (a n).1 (a n₀).1 (a n).2 (a n₀).2 (hPair n)
  have hWeighted (n : Names) : ((P n).withDensity (w ∘ read n)).map (read n) = ν.withDensity w :=
    map_withDensity_comp_of_preserving ⟨hRead n, hLaw n⟩ hw
  have hν : SFinite ν := by
    have : IsFiniteMeasure (subperiodMarkExteriorPrior b l) := subperiodMarkExteriorPrior_isFinite b hl
    let ρ := canonicalSubperiodFrozenMarkPrior b l hr (a n₀).1.val (a n₀).2.val F
    have : IsFiniteMeasure ρ := by unfold ρ canonicalSubperiodFrozenMarkPrior; infer_instance
    let μ := ρ.prod (volume : Measure (I → Pos))
    have : IsFiniteMeasure μ := by unfold μ; infer_instance
    have : SFinite (P n₀) := by
      change SFinite (μ.withDensity _)
      exact Measure.withDensity.instSFinite
    rw [← hLaw n₀]
    infer_instance
  have hErase : Measurable erase := measurable_from_prod_countable_right fun n ↦
    measurable_canonicalSubperiodPairNamedErase b F s τ σ π n j
  rw [Measure.prod_smul_left, Measure.count, Measure.prod_sum_left, Measure.sum_fintype,
    Measure.map_smul _ hErase.aemeasurable]
  congr 1
  ext A hA
  rw [Measure.map_apply hErase hA, Measure.finsetSum_apply, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro n _
  let e := subperiodCommonLabelErase b F s (a n).1.val (a n).2.val
    (canonicalSubperiodPairNamedRoot b F s τ n j) (n.symm j).property
  change ((Measure.dirac n).prod (ν.withDensity w)) (erase ⁻¹' A) =
    (((P n).withDensity (w ∘ read n)).map e) A
  have hMk : Measurable (Prod.mk n : Paired → Names × Paired) := measurable_const.prodMk measurable_id
  rw [Measure.dirac_prod, ← hWeighted n, Measure.map_map hMk (hRead n),
    ← Measure.map_apply hErase hA, Measure.map_map hErase (hMk.comp (hRead n))]
  have hMap : erase ∘ (Prod.mk n ∘ read n) =
      subperiodCommonLabelErase b F s (a n).1.val (a n).2.val
        (canonicalSubperiodPairNamedRoot b F s τ n j) (n.symm j).property :=
    funext (canonicalSubperiodPairNamedErase_readout b F s τ σ π n j)
  exact congrArg (fun f ↦ (((P n).withDensity (w ∘ read n)).map f) A) hMap

end
end BoseEinstein
