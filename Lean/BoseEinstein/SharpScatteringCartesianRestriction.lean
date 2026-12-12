import BoseEinstein.SharpScatteringCanonicalLocalization
import BoseEinstein.SharpScatteringCutColumn

/-!
# The annular shell cutoff on a physical Cartesian restriction
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped Classical ENNReal NNReal InnerProductSpace
open private cutBranchColumn summable_cartesianCutBranchExpectation cutInsideMeasure_eq_pi
  from BoseEinstein.CanonicalTerminalOccupationProjection

noncomputable section

set_option maxHeartbeats 1100000

variable {b : Box} {l : ℝ} (hl : 0 < l) (hL : 1 + 6 * l ≤ b.side.val)

local notation "Q" => annularScatteringCutCube l
local notation "hQ" => measurableSet_annularScatteringCutCube l
local notation "hSub" => annularScatteringCutCube_subset_fundamental b.side hL
local notation "P" => localTorusPositionLift b.side ⁻¹' annularScatteringPartnerCube l
set_option quotPrecheck false in
local notation "hP" => (measurePreserving_localTorusPositionLift b.side).measurable (measurableSet_localHalfOpenCube _ _)

variable {I J : Finset (Fin b.particles) → Type*}
  (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S (annularScatteringCutCube l))))

theorem cartesianCutWaveExpectation_annularTruncation_eq_sum
    [∀ S, Countable (I S)] (g : ConfigurationL2 b) (N : ℕ) :
    (∀ S, HilbertBasis (I S) ℂ (Lp ℂ 2 (cutInsideMeasure b S Q))) →
    (cartesianCutWaveExpectation b («Q» := Q) hQ hSub B g (annularScatteringCartesianTruncation hl N)).re =
      ∑ S : Finset (Fin b.particles), if S.card ≤ N then
        ∑' a : J S, let f := cutBranchColumn b («Q» := Q) hQ hSub B g S a
          (⟪f, annularScatteringCartesianSectorOperator hl S.card f⟫_ℂ).re
      else 0 := by
  intro A
  let U := annularScatteringCartesianTruncation hl N
  let eval := Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ U).restrictScalars ℝ)
  let F (S : Finset (Fin b.particles)) (a : J S) :=
    vectorExpectation (lp.single 2 S.card (cutBranchColumn b («Q» := Q) hQ hSub B g S a))
  change eval (∑ S, ∑' a, F S a) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [eval.map_tsum (summable_cartesianCutBranchExpectation b («Q» := Q) hQ hSub A B g S)]
  have h (a : J S) : eval (F S a) = if S.card ≤ N then
      (⟪cutBranchColumn b («Q» := Q) hQ hSub B g S a, annularScatteringCartesianSectorOperator hl S.card
        (cutBranchColumn b («Q» := Q) hQ hSub B g S a)⟫_ℂ).re else 0 :=
    annularScatteringCartesianTruncation_single_quadratic hl N S.card (cutBranchColumn b («Q» := Q) hQ hSub B g S a)
  calc
    _ = ∑' a : J S, if S.card ≤ N then
        (⟪cutBranchColumn b («Q» := Q) hQ hSub B g S a, annularScatteringCartesianSectorOperator hl S.card
          (cutBranchColumn b («Q» := Q) hQ hSub B g S a)⟫_ℂ).re else 0 := tsum_congr h
    _ = _ := by_cases (fun hn : S.card ≤ N ↦ by simp only [hn, ite_true])
      (fun hn ↦ by simp only [hn, ite_false, tsum_zero])

/-- Sum the physical pair norms over the spatial cut branches, and discard
the branches above the local number cutoff. -/
theorem cartesianCutWaveExpectation_annularTruncation_le_of_branch
    [∀ S, Countable (I S)] (g : ConfigurationL2 b) (N : ℕ) :
    (∀ S, HilbertBasis (I S) ℂ (Lp ℂ 2 (cutInsideMeasure b S Q))) →
    (∀ x ∈ Q, ∀ y ∈ Q, positionDisplacementNorm (x - y) < b.side.val / 2) →
    (∀ S : Finset (Fin b.particles),
      (∑' a : J S, let f := cutBranchColumn b («Q» := Q) hQ hSub B g S a
        (⟪f, annularScatteringCartesianSectorOperator hl S.card f⟫_ℂ).re) =
        ∑ i : S, ∑ j : {k : S // k ≠ i},
          ‖annularCutCartesianJointPairOperator i hl j (annularCutCartesianJointWave i hL g)‖ ^ 2) →
    (cartesianCutWaveExpectation b («Q» := Q) hQ hSub B g (annularScatteringCartesianTruncation hl N)).re ≤
      (⟪g, annularScatteringWindowOperator b hl P hP g⟫_ℂ).re := by
  intro A hChart hBranch
  rw [cartesianCutWaveExpectation_annularTruncation_eq_sum hl hL B g N A,
    annularScatteringWindowOperator, isolatedShellSectorOperator_quadratic]
  refine le_trans ?_ ((sum_annularTorusPairOperator_norm_sq_eq_sum_cut hl hL g hChart).symm.trans_le ?_)
  · exact Finset.sum_le_sum fun S _ ↦ by
      by_cases hN : S.card ≤ N
      · rw [ite_eq_left hN, hBranch S]
      · simp only [ite_eq_right hN]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr (congrArg (fun E : Fintype {k : Fin b.particles // k ≠ i} ↦ @Finset.univ _ E)
      (Subsingleton.elim _ _)) (fun j _ ↦ rfl)

/-- Parseval and local label reindexing identify the complete shell
expectation in a labelled cut sector with its joint pair norms. -/
theorem annularScatteringCartesianBranch_quadratic (S : Finset (Fin b.particles)) (g : ConfigurationL2 b) :
    (∑' a : J S, let f := cutBranchColumn b («Q» := Q) hQ hSub B g S a
      (⟪f, annularScatteringCartesianSectorOperator hl S.card f⟫_ℂ).re) =
      ∑ i : S, ∑ j : {k : S // k ≠ i},
        ‖annularCutCartesianJointPairOperator i hl j (annularCutCartesianJointWave i hL g)‖ ^ 2 := by
  let μ := annularCutRootMeasure l
  let K := annularScatteringCartesianKernel l
  let Pc := annularScatteringPartnerCube l
  let D := annularScatteringCartesianExclusion l
  let hK := measurable_annularScatteringCartesianKernel l
  let hPc : MeasurableSet Pc := measurableSet_localHalfOpenCube _ _
  let hD := measurableSet_annularScatteringCartesianExclusion l
  let C := (sharpScatteringAnnulus_data hl).2.2.2.choose
  let hC := annularScatteringCartesianKernel_rowBound hl
  let f (a : J S) := cutBranchColumn b («Q» := Q) hQ hSub B g S a
  let w (i : S) (j : {k : S // k ≠ i}) (a : J S) :=
    ‖isolatedShellPairOperator μ K Pc D hK hPc hD C hC i j
      (shellConfigurationReindex μ (annularCutFiniteLabelEquiv S) (f a))‖ ^ 2
  have hPair (i : S) (j : {k : S // k ≠ i}) : HasSum (w i j)
      (‖annularCutCartesianJointPairOperator i hl j (annularCutCartesianJointWave i hL g)‖ ^ 2) :=
    hasSum_annularCutCartesianJointPairOperator_cutBranchColumn hl B i j hL g
  have hBranch (i : S) : Summable (fun a ↦ ∑ j, w i j a) :=
    (hasSum_sum (s := Finset.univ) (fun j _ ↦ hPair i j)).summable
  calc
    _ = ∑' a : J S, ∑ i, ∑ j, w i j a := by
      apply tsum_congr
      intro a
      change (⟪f a, isolatedShellSectorOperator μ K Pc D hK hPc hD C hC (f a)⟫_ℂ).re = _
      rw [← isolatedShellSectorOperator_quadratic_reindex μ K Pc D hK hPc hD C hC (annularCutFiniteLabelEquiv S),
        isolatedShellSectorOperator_quadratic]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr (congrArg (fun E : Fintype {k : S // k ≠ i} ↦ @Finset.univ _ E)
        (Subsingleton.elim _ _)) (fun j _ ↦ rfl)
    _ = ∑ i : S, ∑ j : {k : S // k ≠ i}, ∑' a : J S, w i j a := by
      rw [Summable.tsum_finsetSum (fun i _ ↦ hBranch i)]
      exact Finset.sum_congr rfl fun i _ ↦ Summable.tsum_finsetSum (fun j _ ↦ (hPair i j).summable)
    _ = _ := Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ (hPair i j).tsum_eq))

/-- Every bounded local number truncation is dominated by the physical
annular operator in the shifted unit partner window. -/
theorem cartesianCutWaveExpectation_annularTruncation_le
    [∀ S, Countable (I S)] (B₀ : ∀ S, HilbertBasis (I S) ℂ (Lp ℂ 2 (cutInsideMeasure b S Q)))
    (g : ConfigurationL2 b) (N : ℕ)
    (hChart : ∀ x ∈ Q, ∀ y ∈ Q, positionDisplacementNorm (x - y) < b.side.val / 2) :
    (cartesianCutWaveExpectation b («Q» := Q) hQ hSub B g (annularScatteringCartesianTruncation hl N)).re ≤
      (⟪g, annularScatteringWindowOperator b hl P hP g⟫_ℂ).re :=
  cartesianCutWaveExpectation_annularTruncation_le_of_branch hl hL B g N B₀ hChart
    (fun S ↦ annularScatteringCartesianBranch_quadratic hl hL B S g)

end
end BoseEinstein
