import BoseEinstein.CanonicalSubperiodTerminalPairNameUnary

/-! # The actual home-site unary law under independent original names -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (F : Finset (Fin b.particles)) (s : RemainingArm F → Bool)
  (τ σ : Equiv.Perm (Fin b.particles))
  (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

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
local notation "root[" n "," j "]" => canonicalSubperiodPairNamedRoot b F s τ n j
local notation "tag[" π "," n "," j "]" => canonicalSubperiodPairNamedTag b F s τ σ π n j
local notation "named[" π "," n "," j "]" => canonicalSubperiodPairNamedAssignment b F s τ σ π n j
local notation "bath[" π "," n "," j "," p "]" => canonicalSubperiodPairNamedBath b F s τ σ π n j p
local notation "unary" => subperiodTerminalRetainedUnaryDensity v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "labelLaw" => canonicalSubperiodTerminalAssignmentUnaryDeletion v l hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "selected" => fun τ σ ↦ canonicalSubperiodClosedSelectionSummand b v l hr τ σ F radius regularity
  clearance anchorCap visitorCap baseline fill

/-- The actual terminal unary weight, including home and compactness, on
physical pair coordinates. The reference names serve to read the bath. -/
def canonicalSubperiodPairTerminalUnaryWeight (π : Left ≃ Right) (n : Names) (j : Left)
    {m : ℕ} (site : Fin 3 → Fin m) (width denom : ℝ) (Q : Set Pos) (p : Paired) : ℝ≥0∞ :=
  let t := tag[π, n, j]
  let a := named[π, n, j]
  let A : Set (SubperiodRemainderFibre b t) := {y | a ∈ subperiodTerminalSiteRetention site t y}
  A.indicator (fun y ↦ ENNReal.ofReal ((∫ x in Q, unary t y a width x) / denom)) bath[π, n, j, p]

local notation "weight" => canonicalSubperiodPairTerminalUnaryWeight b F s τ σ v hr radius regularity clearance
  anchorCap visitorCap baseline fill

theorem measurable_canonicalSubperiodPairTerminalUnaryWeight (π : Left ≃ Right) (n : Names) (j : Left)
    {m : ℕ} (site : Fin 3 → Fin m) (width denom : ℝ) (Q : Set Pos) :
    Measurable (weight π n j site width denom Q) :=
  ((((measurable_subperiodTerminalUnaryCellProbability tag[π, n, j] named[π, n, j] v hr radius regularity
      clearance anchorCap visitorCap baseline fill width Q).div_const denom).ennreal_ofReal).indicator
    (measurableSet_mem_subperiodTerminalSiteRetention site tag[π, n, j] named[π, n, j])).comp
      (measurable_canonicalSubperiodPairNamedBath b F s τ σ π n j)

theorem canonicalSubperiodPairTerminalUnaryWeight_eq (π : Left ≃ Right) (n n' : Names)
    (j : Left) {m : ℕ} (site : Fin 3 → Fin m) (width denom : ℝ) (Q : Set Pos) (p : Paired) :
    weight π n j site width denom Q p = weight π n' j site width denom Q p := by
  have hEq := canonicalSubperiodPairNamedAtSite_iff b F s τ σ π n n' j p site
  have hRaw := canonicalSubperiodPairNamedUnaryRaw_eq b F s τ σ v hr radius regularity clearance
    anchorCap visitorCap baseline fill π n n' j p width
  have hUnary := congrArg (deletionNormalizedDensity volume) hRaw
  unfold canonicalSubperiodPairTerminalUnaryWeight
  dsimp only
  let A : Set (SubperiodRemainderFibre b tag[π, n, j]) := {y | named[π, n, j] ∈
    subperiodTerminalSiteRetention site tag[π, n, j] y}
  let A' : Set (SubperiodRemainderFibre b tag[π, n', j]) := {y | named[π, n', j] ∈
    subperiodTerminalSiteRetention site tag[π, n', j] y}
  by_cases h : subperiodTerminalAssignmentAtSite tag[π, n, j] site bath[π, n, j, p] named[π, n, j]
  · have hin : bath[π, n, j, p] ∈ A :=
      (mem_subperiodTerminalSiteRetention site tag[π, n, j] bath[π, n, j, p] named[π, n, j]).mpr h
    have hin' : bath[π, n', j, p] ∈ A' :=
      (mem_subperiodTerminalSiteRetention site tag[π, n', j] bath[π, n', j, p] named[π, n', j]).mpr
      (hEq.mp h)
    rw [indicator_of_mem hin (fun y ↦ ENNReal.ofReal ((∫ x in Q, unary tag[π, n, j] y named[π, n, j] width x) / denom)),
      indicator_of_mem hin' (fun y ↦ ENNReal.ofReal ((∫ x in Q, unary tag[π, n', j] y named[π, n', j] width x) / denom))]
    exact congrArg (fun f : Pos → ℝ ↦ ENNReal.ofReal ((∫ x in Q, f x) / denom)) hUnary
  · have hn : bath[π, n, j, p] ∉ A := fun hp ↦ h ((mem_subperiodTerminalSiteRetention site _ _ _).mp hp)
    have hn' : bath[π, n', j, p] ∉ A' := fun hp ↦ h (hEq.mpr ((mem_subperiodTerminalSiteRetention site _ _ _).mp hp))
    exact (indicator_of_notMem hn _).trans (indicator_of_notMem hn' _).symm


set_option maxHeartbeats 1900000 in
private theorem pairTerminalWeightedReadout_eq_labelLaw
    (q : ℝ) (π : Left ≃ Right) (n : Names) (j : Left) {m : ℕ} (site : Fin 3 → Fin m)
    (width : ℝ) {denom : ℝ} (hDenom : 0 < denom) (Q : Set Pos) :
    let ac := (Assignments).symm (π, n)
    let t := tag[π, n, j]
    let a := named[π, n, j]
    let A : Set (SubperiodRemainderFibre b t) := {y | a ∈ subperiodTerminalSiteRetention site t y}
    let read := canonicalSubperiodPairedPositionReadout b F τ s ac.1
    (((selected ac.1.val ac.2.val) q s).withDensity (weight π n j site width denom Q ∘ read)).map
        (subperiodCommonLabelErase b F s ac.1.val ac.2.val root[n, j] (n.symm j).property) =
      (labelLaw t a q width Q A (ENNReal.ofReal denom)⁻¹).map (Sigma.mk t) := by
  intro ac t a A read
  let S := splitCanonicalSubperiodRootBath b (n.symm j).val F (root[n, j]).property
  let φ : G → SubperiodRemainderFibre b t := Prod.fst ∘ S
  let P := (selected ac.1.val ac.2.val) q s
  let U (y : SubperiodRemainderFibre b t) := ∫ x in Q, unary t y a width x
  let f (y : SubperiodRemainderFibre b t) := ENNReal.ofReal (U y / denom)
  have hφ : Measurable φ := measurable_fst.comp S.measurable
  have hMk : Measurable (Sigma.mk t : SubperiodRemainderFibre b t → Ω) :=
    Measurable.of_le_map (iInf_le _ t)
  have hA : MeasurableSet A := measurableSet_mem_subperiodTerminalSiteRetention site t a
  have hU : Measurable U :=
    measurable_subperiodTerminalUnaryCellProbability t a v hr radius regularity clearance
      anchorCap visitorCap baseline fill width Q
  have hF : Measurable (A.indicator f) := (hU.div_const denom).ennreal_ofReal.indicator hA
  have hRead : weight π n j site width denom Q ∘ read = A.indicator f ∘ φ := by
    funext p
    exact congrArg (A.indicator f ∘ φ) (canonicalSubperiodPairInsertNames_readout b F s τ ac.1 p)
  have hMap : (P.withDensity (A.indicator f ∘ φ)).map φ = (P.map φ).withDensity (A.indicator f) :=
    map_withDensity_comp_of_preserving ⟨hφ, rfl⟩ hF
  have hBase : P.map φ = canonicalSubperiodTerminalAssignmentDeletion b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill t a q univ := by
    unfold canonicalSubperiodTerminalAssignmentDeletion
    change P.map φ = (P.restrict {p | p.2 root[n, j] ∈ (univ : Set Pos)}).map φ
    simp
  have hErase : subperiodCommonLabelErase b F s ac.1.val ac.2.val root[n, j] (n.symm j).property =
      Sigma.mk t ∘ φ := rfl
  rw [hRead, hErase, ← Measure.map_map hMk hφ, hMap, withDensity_indicator hA, hBase]
  congr 1
  rw [canonicalSubperiodTerminalAssignmentUnaryDeletion, ← withDensity_smul _ hU.ennreal_ofReal]
  congr 1
  funext y
  change ENNReal.ofReal (U y / denom) = (ENNReal.ofReal denom)⁻¹ * ENNReal.ofReal (U y)
  rw [ENNReal.ofReal_div_of_pos hDenom, div_eq_mul_inv, mul_comm]


set_option maxHeartbeats 1900000 in
/-- At fixed recorded anchors, physical pairing and nominated incoming
anchor, weighting by the actual home-site terminal unary and drawing an
independent uniform original name gives the averaged canonical tagged
assignment deletion law. -/
theorem canonicalSubperiodPairTerminalUnaryMeasure_uniform
    [MeasurableSpace Names] [MeasurableSingletonClass Names]
    (hl : 0 < l) (q : ℝ) (π : Left ≃ Right) (n₀ : Names) (j : Left)
    {m : ℕ} (site : Fin 3 → Fin m) (width : ℝ) {denom : ℝ} (hDenom : 0 < denom) (Q : Set Pos) :
    let c := (Fintype.card Names : ℝ≥0∞)⁻¹
    let ν := canonicalSubperiodFixedPairEndpointLaw b F τ σ s v l hr radius regularity clearance
      anchorCap visitorCap baseline fill q π n₀
    let w := weight π n₀ j site width denom Q
    let erase := fun p : Names × Paired ↦ canonicalSubperiodPairNamedErase b F s τ σ π p.1 j p.2
    (((c • (Measure.count : Measure Names)).prod (ν.withDensity w)).map erase) =
      c • ∑ n : Names,
        let t := tag[π, n, j]
        let a := named[π, n, j]
        (labelLaw t a q width Q {y | a ∈ subperiodTerminalSiteRetention site t y} (ENNReal.ofReal denom)⁻¹).map
          (Sigma.mk t) := by
  intro c ν w erase
  rw [canonicalSubperiodPairNamedErase_uniform b F s τ σ v l hr radius regularity clearance anchorCap
    visitorCap baseline fill hl q π n₀ j w
    (measurable_canonicalSubperiodPairTerminalUnaryWeight b F s τ σ v hr radius regularity clearance
      anchorCap visitorCap baseline fill π n₀ j site width denom Q)]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  have hWeight : w = weight π n j site width denom Q := funext
    (canonicalSubperiodPairTerminalUnaryWeight_eq b F s τ σ v hr radius regularity clearance anchorCap
      visitorCap baseline fill π n₀ n j site width denom Q)
  rw [hWeight]
  exact pairTerminalWeightedReadout_eq_labelLaw b F s τ σ v l hr radius regularity clearance anchorCap
    visitorCap baseline fill q π n j site width hDenom Q

end
end BoseEinstein
