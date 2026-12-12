import BoseEinstein.OpenArmSplitSubperiodEndpointModel

/-! # Each subperiod arm uses only its own half-assignment -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable {b : Box} (root : Fin b.particles) (v : Interaction) (r : ℝ)
variable (τ σ τ' σ' : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))

private theorem mem_single_owner {V : Type*} (dec : DecidableEq V) {a c : Option V} {j : V}
    (h : @openArmCutComparisonOwner V dec a c = .inr (.inl j)) : a = some j ∨ c = some j := by
  rcases a with (_ | i) <;> rcases c with (_ | k)
  · cases h
  · exact Or.inr (congrArg some (Sum.inl.inj (Sum.inr.inj h)))
  · exact Or.inl (congrArg some (Sum.inl.inj (Sum.inr.inj h)))
  · by_cases he : i = k
    · simp only [openArmCutComparisonOwner, he, ite_true, Sum.inr.injEq, Sum.inl.injEq] at h
      exact Or.inr (congrArg some h)
    · simp [openArmCutComparisonOwner, he] at h

private abbrev splitSidePieces (d : Fin 2) :=
  subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d) (subperiodSplitTrajectory b root r)
    (measurable_subperiodSplitTrajectory b root r)

private theorem splitSidePieces_factor_eq_one (d : Fin 2) (j : RemainingArm F) (h : j.val.2 ≠ d)
    (z : SubperiodSplitFrozenArray b root F) (a : SubperiodSplitArm b) :
    (splitSidePieces root r τ σ F d).factor subperiodArmInterval v r (.inr (.inl j)) z (fun _ ↦ a) = 1 := by
  let P := splitSidePieces root r τ σ F d
  have hOwner (i : Fin b.particles) (s : Unit) : P.owner i s ≠ some j := by
    intro he
    change (if hi : subperiodCanonicalAssignment τ σ d i ∈ F then none
      else some (⟨(subperiodCanonicalAssignment τ σ d i, d), hi⟩ : RemainingArm F)) = _ at he
    split at he
    · cases he
    · exact h (congrArg (fun k : RemainingArm F ↦ k.val.2) (Option.some.inj he)).symm
  change P.factor subperiodArmInterval v r _ z (fun _ ↦ a) = 1
  unfold PhysicalPieces.factor
  apply Finset.prod_eq_one
  intro e _
  have he : P.comparisonOwner e ≠ .inr (.inl j) := by
    intro hh
    unfold PhysicalPieces.comparisonOwner at hh
    have hr := mem_single_owner _ hh
    exact hr.elim (hOwner _ _) (hOwner _ _)
  exact ite_eq_right he

/-- The opposite half contributes the identity to the unary interaction
factor, even though the full slice includes both halves. -/
theorem subperiodSplitArmWeight_eq_ownHalf (z : SubperiodSplitFrozenArray b root F)
    (j : RemainingArm F) (a : SubperiodSplitArm b) :
    subperiodSplitArmWeight b root v (r := r) τ σ F j (z, a) =
      (splitSidePieces root r τ σ F j.val.2).factor subperiodArmInterval v r
        (.inr (.inl j)) z (fun _ ↦ a) := by
  have hSide : j.val.2 = 0 ∨ j.val.2 = 1 := by
    rcases j with ⟨⟨i, d⟩, hi⟩
    fin_cases d <;> simp
  change (splitSidePieces root r τ σ F 0).factor subperiodArmInterval v r (.inr (.inl j)) z (fun _ ↦ a) *
    (splitSidePieces root r τ σ F 1).factor subperiodArmInterval v r (.inr (.inl j)) z (fun _ ↦ a) = _
  rcases hSide with h | h
  · rw [splitSidePieces_factor_eq_one root v r τ σ F 1 j (by simpa only [h] using (by decide : (0 : Fin 2) ≠ 1)) z a,
      mul_one, h]
  · rw [splitSidePieces_factor_eq_one root v r τ σ F 0 j (by simpa only [h] using (by decide : (1 : Fin 2) ≠ 0)) z a,
      one_mul, h]

variable (x y : Torus b.side) (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (S : Finset (Fin b.particles)) (fill : SubperiodSplitArm b)

/-- Keeping a side assignment fixed preserves the corresponding pinned
arm law including the contact weight and terminal test. -/
theorem subperiodSplitTestedArmMeasure_eq_of_ownHalf (hr : 0 < r)
    (z : SubperiodSplitFrozenArray b root F) (j : RemainingArm F)
    (hOwn : subperiodCanonicalAssignment τ σ j.val.2 = subperiodCanonicalAssignment τ' σ' j.val.2) :
    subperiodSplitTestedArmMeasure b root v τ σ F hr x y radius regularity clearance
        anchorCap visitorCap baseline S fill z j =
      subperiodSplitTestedArmMeasure b root v τ' σ' F hr x y radius regularity clearance
        anchorCap visitorCap baseline S fill z j := by
  have hTag : subperiodCanonicalAnchorTag τ σ j.val = subperiodCanonicalAnchorTag τ' σ' j.val := by
    simp only [subperiodCanonicalAnchorTag, hOwn]
  have hLift : subperiodSplitLiftedKernel b hr root τ σ x y j.val z.1 =
      subperiodSplitLiftedKernel b hr root τ' σ' x y j.val z.1 := by
    simp only [subperiodSplitLiftedKernel, subperiodSplitArmPins_eq_observed, Kernel.comap_apply, hTag]
  have hWeight (a : SubperiodSplitArm b) : subperiodSplitArmWeight b root v (r := r) τ σ F j (z, a) =
      subperiodSplitArmWeight b root v (r := r) τ' σ' F j (z, a) := by
    rw [subperiodSplitArmWeight_eq_ownHalf, subperiodSplitArmWeight_eq_ownHalf]
    simp only [splitSidePieces, hOwn]
  unfold subperiodSplitTestedArmMeasure
  simp only [hLift, hWeight]

end
end BoseEinstein
