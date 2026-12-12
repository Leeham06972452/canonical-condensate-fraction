import BoseEinstein.CartesianCutExponentialBranch

/-! # The canonical cut expectation as a bounded quadratic form on waves -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection
open private cutInsideReindex cutBranchColumn hasSum_cutBranchColumn_norm_sq
  summable_cartesianCutBranchExpectation from BoseEinstein.CanonicalTerminalOccupationProjection
open private exchangeColumnCLM from BoseEinstein.SharpScatteringSpectatorTrace

noncomputable section

variable (b : Box) {Q : Set (Fin 3 → ℝ)} (hQ : MeasurableSet Q)
  (hSub : Q ⊆ localHalfOpenCube 0 b.side.val)
  [IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict Q)]
  {I J : Finset (Fin b.particles) → Type*} [∀ S, Countable (I S)]
  (A : ∀ S, HilbertBasis (I S) ℂ (Lp ℂ 2 (cutInsideMeasure b S Q)))
  (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S Q)))

private def cutColumnMap (S : Finset (Fin b.particles)) (j : J S) :
    ConfigurationL2 b →L[ℂ] CartesianCutSector Q S.card :=
  (cutInsideReindex b S Q).toContinuousLinearMap.comp
    ((exchangeColumnCLM (ν := cutInsideMeasure b S Q) (B S j)).comp (localCubeCutRestrict b S hQ hSub))

private theorem cutColumnMap_apply (S : Finset (Fin b.particles)) (j : J S)
    (v : ConfigurationL2 b) : cutColumnMap b hQ hSub B S j v = cutBranchColumn b hQ hSub B v S j := rfl

include A in
private theorem hasSum_cutColumnMap_single_norm_sq (S : Finset (Fin b.particles))
    (v : ConfigurationL2 b) :
    HasSum (fun j ↦ ‖lp.single 2 S.card (cutColumnMap b hQ hSub B S j v)‖ ^ 2)
      (‖localCubeCutRestrict b S hQ hSub v‖ ^ 2) := by
  simpa only [lp.norm_single (show 0 < (2 : ℝ≥0∞) by norm_num), cutColumnMap_apply] using
    hasSum_cutBranchColumn_norm_sq b hQ hSub A B v S

private def cutBranchColumnLinear (S : Finset (Fin b.particles)) :
    ConfigurationL2 b →ₗ[ℂ] lp (fun _ : J S ↦ CartesianCutFock Q) 2 where
  toFun v := ⟨fun j ↦ lp.single 2 S.card (cutColumnMap b hQ hSub B S j v),
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (hasSum_cutColumnMap_single_norm_sq b hQ hSub A B S v).summable)⟩
  map_add' v w := by
    apply lp.ext
    funext j
    change lp.single 2 S.card (cutColumnMap b hQ hSub B S j (v + w)) = _
    rw [map_add, lp.single_add]
    rfl
  map_smul' c v := by
    apply lp.ext
    funext j
    change lp.single 2 S.card (cutColumnMap b hQ hSub B S j (c • v)) = _
    rw [map_smul, lp.single_smul]
    rfl

private def cutBranchColumnsCLM (S : Finset (Fin b.particles)) :
    ConfigurationL2 b →L[ℂ] lp (fun _ : J S ↦ CartesianCutFock Q) 2 :=
  (cutBranchColumnLinear b hQ hSub A B S).mkContinuous ‖localCubeCutRestrict b S hQ hSub‖ (fun v ↦ by
    have hn : ‖cutBranchColumnLinear b hQ hSub A B S v‖ = ‖localCubeCutRestrict b S hQ hSub v‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      exact (hilbertSum_hasSum_norm_sq (cutBranchColumnLinear b hQ hSub A B S v)).unique
        (hasSum_cutColumnMap_single_norm_sq b hQ hSub A B S v)
    rw [hn]
    exact (localCubeCutRestrict b S hQ hSub).le_opNorm v)

/-- Pull an arbitrary bounded local observable back through the exact
labelled sharp-cut trace. This gives a bounded sesquilinear form on waves. -/
def cartesianCutWaveObservable (M : CartesianCutFock Q →L[ℂ] CartesianCutFock Q) :
    ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  ∑ S : Finset (Fin b.particles),
    let T := cutBranchColumnsCLM b hQ hSub A B S
    T.adjoint.comp ((hilbertSumEffect (fun _ : J S ↦ M) (norm_nonneg M) (fun _ ↦ le_rfl)).comp T)

theorem inner_cartesianCutWaveObservable (M : CartesianCutFock Q →L[ℂ] CartesianCutFock Q)
    (u v : ConfigurationL2 b) :
    ⟪u, cartesianCutWaveObservable b hQ hSub A B M v⟫_ℂ =
      ∑ S : Finset (Fin b.particles), ∑' j,
        ⟪lp.single 2 S.card (cutBranchColumn b hQ hSub B u S j),
          M (lp.single 2 S.card (cutBranchColumn b hQ hSub B v S j))⟫_ℂ := by
  rw [cartesianCutWaveObservable, sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply,
    lp.inner_eq_tsum]
  rfl

theorem cartesianCutWaveExpectation_eq_inner_observable (M : CartesianCutFock Q →L[ℂ] CartesianCutFock Q)
    (v : ConfigurationL2 b) :
    cartesianCutWaveExpectation b hQ hSub B v M =
      ⟪v, cartesianCutWaveObservable b hQ hSub A B M v⟫_ℂ := by
  rw [inner_cartesianCutWaveObservable, cartesianCutWaveExpectation, sum_apply]
  apply Finset.sum_congr rfl
  intro S _
  exact (ContinuousLinearMap.apply ℂ ℂ M).map_tsum
    (summable_cartesianCutBranchExpectation b hQ hSub A B v S)

end
end BoseEinstein
