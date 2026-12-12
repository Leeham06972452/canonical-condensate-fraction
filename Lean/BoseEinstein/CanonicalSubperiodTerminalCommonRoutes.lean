import BoseEinstein.CanonicalSubperiodTerminalCommonSlice

/-! # Both terminal endpoint laws on the same physical exterior -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (F : Finset (Fin b.particles))
  (s : RemainingArm F → Bool) (τ σ : Equiv.Perm (Fin b.particles))
  (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "I" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "E[" R "]" => Obs × ({i : I // i ∉ R} → Pos)
local notation "Ω" => SubperiodRemainder b

set_option maxHeartbeats 2000000 in
/-- Both terminal unary deletion sums are Markov mixtures with the same
physical pre-deletion exterior. Changing the terminal cell or the
measurable label constraints only changes the intensity and label kernel. -/
theorem canonicalSubperiodCommonCellLaw_two_terminalLabelSums
    (hl : 0 < l) (hSide : r ≤ b.side.val ^ 2) (q width : ℝ)
    (cells : I → Set Pos) (hCell : ∀ j, MeasurableSet (cells j)) (R : Finset I)
    (hRetCell : ∀ i : R, cells i.val = univ)
    (hFree : R ⊆ Finset.univ.filter (fun i ↦ ∀ j : RemainingArm F,
      canonicalSubperiodRemainingPair b F j = i → s j = false))
    (B₁ B₂ : R → Set E[R]) (hB₁ : ∀ i, MeasurableSet (B₁ i)) (hB₂ : ∀ i, MeasurableSet (B₂ i))
    (Q₁ Q₂ : Set Pos) {denom₁ denom₂ : ℝ} (hDenom₁ : 0 < denom₁) (hDenom₂ : 0 < denom₂)
    (fallback : Ω) :
    let T := splitOpenArmRecordedPositions (Z := Obs) (X := Pos) R
    let P := canonicalSubperiodCommonCellLaw b v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q s cells
    let ν := P.map (Prod.fst ∘ T)
    let region := canonicalSubperiodCommonRetainedSlice b F s τ σ width R
    let intensity (B : R → Set E[R]) (Q : Set Pos) (denom : ℝ) :=
      deletionLabelWeight (canonicalSubperiodCommonLabelWeight b v hr τ σ F radius regularity clearance
        anchorCap visitorCap baseline fill cells R (fun i ↦ B i ∩ region) denom Q)
    let free (i : R) := subperiodCommonLabel_not_recorded b F s i.val
      (Finset.mem_filter.mp (hFree i.property)).2
    let tag (i : R) := subperiodCommonLabelTag b F s τ σ i.val (free i)
    let assignment (i : R) := subperiodCommonLabelAssignment b F s τ σ i.val (free i)
    let labelSum (B : R → Set E[R]) (Q : Set Pos) (denom : ℝ) :=
      ∑ i : R, (canonicalSubperiodTerminalAssignmentUnaryDeletion v l hr radius regularity clearance
        anchorCap visitorCap baseline fill (tag i) (assignment i) q width Q
        (subperiodCommonLabelBathSlice b F s τ σ cells R i (B i) width)
        (ENNReal.ofReal denom)⁻¹).map (Sigma.mk (tag i))
    ∃ K₁ K₂ : Kernel E[R] Ω, IsMarkovKernel K₁ ∧ IsMarkovKernel K₂ ∧
      K₁ ∘ₘ ν.withDensity (fun e ↦ ENNReal.ofReal (intensity B₁ Q₁ denom₁ e)) = labelSum B₁ Q₁ denom₁ ∧
      K₂ ∘ₘ ν.withDensity (fun e ↦ ENNReal.ofReal (intensity B₂ Q₂ denom₂ e)) = labelSum B₂ Q₂ denom₂ := by
  intro T P ν region intensity free tag assignment labelSum
  obtain ⟨K₁, hK₁, hLaw₁⟩ := canonicalSubperiodCommonCellLaw_terminalLabelSum b F s τ σ v l hr radius
    regularity clearance anchorCap visitorCap baseline fill hl hSide q width cells hCell R hRetCell hFree
    B₁ hB₁ Q₁ hDenom₁ fallback
  obtain ⟨K₂, hK₂, hLaw₂⟩ := canonicalSubperiodCommonCellLaw_terminalLabelSum b F s τ σ v l hr radius
    regularity clearance anchorCap visitorCap baseline fill hl hSide q width cells hCell R hRetCell hFree
    B₂ hB₂ Q₂ hDenom₂ fallback
  exact ⟨K₁, K₂, hK₁, hK₂, hLaw₁, hLaw₂⟩

end
end BoseEinstein
