import BoseEinstein.WarmTransportClosedTerminalRetention
import BoseEinstein.WarmTransportTerminalRawMass

/-! Summing over physical free roots counts each retained terminal mark once. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportFreeRootTerminalMass warmTransportFreeRootTerminalMass_fill_eq
  from BoseEinstein.WarmTransportTerminalRawMass

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

local notation "Tags" => Finset.powerset (Finset.univ : Finset s.Active)
local notation "L[" F "]" => {i : s.Active // i ∉ F}
local notation "arm" => (fun {F : Finset s.Active} (i : L[F]) (d : Fin 2) ↦
  (Subtype.mk (Subtype.val i, d) (Subtype.property i) : RemainingArm F))

private abbrev WarmTerminalRoot (F : Finset s.Active) (sel : RemainingArm F → Bool) :=
  {i : L[F] // ∀ d : Fin 2, sel (arm i d) = false}

private def warmTransportFreeRootTagByFreezeEquiv :
    s.FreeRootTag ≃ Σ F : Tags, Σ sel : RemainingArm F.val → Bool, s.WarmTerminalRoot F.val sel where
  toFun t := ⟨⟨t.frozen, Finset.mem_powerset.mpr (Finset.subset_univ t.frozen)⟩, t.selection,
    ⟨⟨t.root, t.root_unfrozen⟩, t.root_unselected⟩⟩
  invFun j := ⟨j.1.val, j.2.1, j.2.2.val.val, j.2.2.val.property, j.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "X" => Torus b.side
local notation "law" => fun F ↦ s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill
local notation "hit" => fun F ↦ s.warmTransportClosedTerminalEvent F r
local notation "keep" => fun F ↦ s.warmTransportClosedRetainedTerminalMass F v r reg clearance cap visitors fill

set_option maxHeartbeats 1500000 in
/-- The original rooted index and the closed expected retained count give
the same total, grouped by the actual freeze and auxiliary selection. -/
theorem sum_warmTransportFreeRootTerminalMass_eq_retained (q : ℝ) (home U : Set X) :
    (∑ t : s.FreeRootTag, warmTransportFreeRootTerminalMass v r reg clearance cap visitors s t
      (s.canonicalFreezeFill t.root) q home U) = ∑ F : Tags, keep F.val q home U := by
  let mass (t : s.FreeRootTag) := warmTransportFreeRootTerminalMass v r reg clearance cap visitors s t fill q home U
  calc
    _ = ∑ t : s.FreeRootTag, mass t := Finset.sum_congr rfl fun t _ ↦
      warmTransportFreeRootTerminalMass_fill_eq v r reg clearance cap visitors s t _ _ q home U
    _ = _ := by
      rw [← (s.warmTransportFreeRootTagByFreezeEquiv).symm.sum_comp mass]
      simp only [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro F _
      unfold warmTransportClosedRetainedTerminalMass
      apply Finset.sum_congr rfl
      intro sel _
      let W (i : L[F.val]) := law F.val q sel (hit F.val home U i)
      let P (i : L[F.val]) := ∀ d : Fin 2, sel (arm i d) = false
      change (∑ i : s.WarmTerminalRoot F.val sel, W i.val) =
        ∑ i : L[F.val], if sel (arm i 0) = true ∨ sel (arm i 1) = true then 0 else W i
      have hTest (i : L[F.val]) : P i ↔ ¬ (sel (arm i 0) = true ∨ sel (arm i 1) = true) := by
        constructor
        · intro h hf
          rcases hf with h0 | h1
          · rw [h 0] at h0
            contradiction
          · rw [h 1] at h1
            contradiction
        · intro h d
          fin_cases d
          · exact Bool.eq_false_iff.mpr (fun hd ↦ h (Or.inl hd))
          · exact Bool.eq_false_iff.mpr (fun hd ↦ h (Or.inr hd))
      rw [← Finset.subtype_univ (p := P), Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : sel (arm i 0) = true ∨ sel (arm i 1) = true
        · simp only [h, ite_true, ite_eq_right ((hTest i).not.mpr (not_not.mpr h))]
        · simp only [h, ite_false, ite_eq_left ((hTest i).mpr h)]

end
end BoseEinstein.OpenArmWholePeriodStitch
