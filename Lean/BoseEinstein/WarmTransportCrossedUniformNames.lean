import BoseEinstein.WarmTransportCrossedNameOrbit

/-! The exact uniform original names in each fixed physical warm crossing. -/

namespace BoseEinstein

open scoped Classical ENNReal

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
  (D : Finset I) (τ σ : Equiv.Perm I)

local notation "Free" => CanonicalFreeMarks D
local notation "Left" => CanonicalAvailableAnchors D τ
local notation "Right" => CanonicalAvailableAnchors D σ
local notation "K" => canonicalFreeAssignmentPairNames D τ σ

/-- The uniform counting law on the original two assignments at a fixed
crossing chooses the deleted original name uniformly, then the surviving
names uniformly. This identity holds for arbitrary joint tests. -/
theorem sum_warmTransportCrossedUniformNames (cross : Left ≃ Right) (endpoint : Left)
    (test : (Σ name : Free, {i : Free // i ≠ name} ≃ {a : Left // a ≠ endpoint}) → ℝ≥0∞) :
    let C := {p : CanonicalAssignmentFibre D τ × CanonicalAssignmentFibre D σ // ((K) p).1 = cross}
    (Fintype.card C : ℝ≥0∞)⁻¹ * ∑ p : C, test (openArmExposeDeletedName endpoint (((K) p.val).2)) =
      (Fintype.card Free : ℝ≥0∞)⁻¹ * ∑ name : Free,
        (Fintype.card ({i : Free // i ≠ name} ≃ {a : Left // a ≠ endpoint}) : ℝ≥0∞)⁻¹ *
          ∑ n : {i : Free // i ≠ name} ≃ {a : Left // a ≠ endpoint}, test ⟨name, n⟩ := by
  intro C
  let e := warmTransportCrossedNames D τ σ cross
  have hCount : Fintype.card C = Fintype.card (Free ≃ Left) := Fintype.card_congr e
  have hSum : (∑ p : C, test (openArmExposeDeletedName endpoint (((K) p.val).2))) =
      ∑ n : Free ≃ Left, test (openArmExposeDeletedName endpoint n) :=
    e.sum_comp (fun n ↦ test (openArmExposeDeletedName endpoint n))
  rw [hCount, hSum]
  exact sum_openArmExposeDeletedName_uniform (canonicalRepresentativeFreeAnchors D τ) endpoint test

end
end BoseEinstein
