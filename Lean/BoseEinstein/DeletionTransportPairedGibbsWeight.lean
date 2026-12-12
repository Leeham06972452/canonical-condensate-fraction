import BoseEinstein.OpenArmReconstructionPairing
import BoseEinstein.DeletionTransportTorusGraph

/-! # The paired-arm cut density in Gibbs position coordinates -/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {I O X : Type*} [Fintype I] [DecidableEq I]

/-- The real unary factor is the product of the two paired arm kernels,
restricted to the allowed cut positions. -/
def openArmPairedUnary (p : I ≃ O) (fixed : Set X)
    (k : I → X → ℝ≥0∞) (l : O → X → ℝ≥0∞) (a : I) : X → ℝ :=
  fixed.indicator fun x ↦ (k a x).toReal * (l (p a) x).toReal

/-- The paired-arm density is the hard exclusion Gibbs weight using the
real unary factors. This identifies the two conventions before any
normalization or conditioning on positions. -/
theorem openArmPairedDensity_eq_positionGibbsWeight
    (p : I ≃ O) (fixed : Set X) (bad : X → X → Prop) [DecidableRel bad]
    (k : I → X → ℝ≥0∞) (l : O → X → ℝ≥0∞) (u : I → X)
    (hk : ∀ a, k a (u a) ≠ ∞) (hl : ∀ a, l (p a) (u a) ≠ ∞) :
    openArmPairedDensity p fixed {q : X × X | ¬ bad q.1 q.2} k l u =
      ENNReal.ofReal (deletionPositionGibbsWeight (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2)
        (openArmPairedUnary p fixed k l) (fun x y ↦ if bad x y then 0 else 1) u) := by
  let T := Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2
  let H (x y : X) : ℝ := if bad x y then 0 else 1
  let allowed := openArmClosedAllowed (I := I) fixed {q : X × X | ¬ bad q.1 q.2}
  change allowed.indicator (fun w ↦ ∏ a, k a (w a) * l (p a) (w a)) u =
    ENNReal.ofReal (deletionPositionGibbsWeight T (openArmPairedUnary p fixed k l) H u)
  unfold deletionPositionGibbsWeight
  by_cases hU : u ∈ allowed
  · have hFixed (a : I) : u a ∈ fixed := hU.1 a
    have hSep (e : I × I) (he : e ∈ T) : H (u e.1) (u e.2) = 1 :=
      ite_eq_right (hU.2 e.1 e.2 (Finset.mem_filter.mp he).2)
    rw [Set.indicator_of_mem hU, Finset.prod_eq_one hSep, mul_one]
    simp only [openArmPairedUnary, Set.indicator_of_mem (hFixed _)]
    rw [ENNReal.ofReal_prod_of_nonneg (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    exact Finset.prod_congr rfl fun a _ ↦ by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hk a), ENNReal.ofReal_toReal (hl a)]
  · rw [Set.indicator_of_notMem hU]
    by_cases hFixed : ∀ a, u a ∈ fixed
    · have hBad : ∃ e ∈ T, bad (u e.1) (u e.2) := by
        by_contra! hh
        exact hU ⟨hFixed, fun a b hab ↦ hh (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩)⟩
      obtain ⟨e, he, hb⟩ := hBad
      rw [Finset.prod_eq_zero he (show H (u e.1) (u e.2) = 0 from ite_eq_left hb), mul_zero, ENNReal.ofReal_zero]
    · obtain ⟨a, ha⟩ := not_forall.mp hFixed
      have hZero : openArmPairedUnary p fixed k l a (u a) = 0 := Set.indicator_of_notMem ha _
      rw [Finset.prod_eq_zero (Finset.mem_univ a) hZero, zero_mul, ENNReal.ofReal_zero]

omit [DecidableEq I] in
/-- The paired cut density on the torus has the sparse graph used in the
overlap theorem when each unary factor is supported close to its anchor. -/
theorem openArmPairedDensity_eq_torusAnchorGibbsWeight
    (L : SideLength) (p : I ≃ O) (fixed : Set (Torus L)) (anchor : I → Torus L) (r s : ℝ)
    (k : I → Torus L → ℝ≥0∞) (l : O → Torus L → ℝ≥0∞) (u : I → Torus L)
    (hk : ∀ a, k a (u a) ≠ ∞) (hl : ∀ a, l (p a) (u a) ≠ ∞)
    (hSupport : ∀ a x, openArmPairedUnary p fixed k l a x ≠ 0 →
      torusDistance L (anchor a) x ≤ 6 * r) :
    openArmPairedDensity p fixed {q : Torus L × Torus L | ¬ torusDistance L q.1 q.2 ≤ s} k l u =
      ENNReal.ofReal (deletionPositionGibbsWeight (deletionTorusAnchorEdges L anchor r s)
        (openArmPairedUnary p fixed k l) (fun x y ↦ if torusDistance L x y ≤ s then 0 else 1) u) := by
  let _ : DecidableEq I := Classical.decEq _
  rw [openArmPairedDensity_eq_positionGibbsWeight p fixed (fun x y ↦ torusDistance L x y ≤ s) k l u hk hl,
    deletionPositionGibbsWeight_torusAnchorEdges L anchor (openArmPairedUnary p fixed k l) r s hSupport]

end
end BoseEinstein
