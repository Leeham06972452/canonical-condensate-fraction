import BoseEinstein.ScatteringTrialSmoothPeriodicProfile

/-!
# Product limits for smooth radial trial sequences

Every lifted pair differential is a scalar radial derivative times a
fixed local Cartesian differential. At fixed particle count, the product
rule transfers scalar convergence and bounds to the full multiplier.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology BigOperators

noncomputable section

private def trialPairDisplacement (b : Box) (p : Fin b.particles × Fin b.particles) :
    LiftedConfiguration b →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b.particles ↦ Fin 3 → ℝ) p.1) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b.particles ↦ Fin 3 → ℝ) p.2)

private def trialLiftPair (b : Box) (f : ℝ → ℝ) (p : Fin b.particles × Fin b.particles)
    (Y : LiftedConfiguration b) : ℝ :=
  scatteringTrialPeriodicPair b.side f (projectScatteringDisplacement b.side (trialPairDisplacement b p Y))

private def trialLiftPairDifferential (b : Box) (g : ℝ → ℝ)
    (p : Fin b.particles × Fin b.particles) (Y : LiftedConfiguration b) : LiftedConfiguration b →L[ℝ] ℝ :=
  g (torusDistance b.side (projectScatteringDisplacement b.side (trialPairDisplacement b p Y)) 0) •
    (scatteringTrialLocalRadialDifferential b.side (trialPairDisplacement b p Y)).comp (trialPairDisplacement b p)

private theorem trialLiftProduct_eq (b : Box) (f : ℝ → ℝ) (Y : LiftedConfiguration b) :
    scatteringTrialFactor (scatteringTrialPeriodicPair b.side f) (projectConfiguration b Y) =
      ∏ p ∈ scatteringTrialPairs (Fin b.particles), trialLiftPair b f p Y := by
  have hProj (p : Fin b.particles × Fin b.particles) :
      projectScatteringDisplacement b.side (trialPairDisplacement b p Y) =
        projectConfiguration b Y p.1 - projectConfiguration b Y p.2 := by
    funext j
    exact AddCircle.coe_sub (p := b.side.val) (Y p.1 j) (Y p.2 j)
  simp only [scatteringTrialFactor, scatteringTrialDeletedFactor, Finset.notMem_empty, and_self,
    not_false_eq_true, Finset.filter_true, trialLiftPair, hProj]

/-- The lifted product differential with pair values and radial
derivatives supplied as separate functions. -/
def scatteringTrialLiftProductDifferential (b : Box) (f g : ℝ → ℝ)
    (Y : LiftedConfiguration b) : LiftedConfiguration b →L[ℝ] ℝ :=
  ∑ p ∈ scatteringTrialPairs (Fin b.particles),
    (∏ q ∈ (scatteringTrialPairs (Fin b.particles)).erase p, trialLiftPair b f q Y) •
      trialLiftPairDifferential b g p Y

private theorem fderiv_trialLiftProduct (b : Box) {R c₀ c₁ : ℝ} (hR : R < b.side.val / 2)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hCore : f =ᶠ[𝓝 0] fun _ ↦ c₀)
    (hTail : ∀ r, R < r → f r = c₁) (hLift : Differentiable ℝ
      (fun x : Fin 3 → ℝ ↦ scatteringTrialPeriodicPair b.side f (projectScatteringDisplacement b.side x)))
    (Y : LiftedConfiguration b) :
    fderiv ℝ (fun Z ↦ scatteringTrialFactor (scatteringTrialPeriodicPair b.side f) (projectConfiguration b Z)) Y =
      scatteringTrialLiftProductDifferential b f (deriv f) Y := by
  simp_rw [trialLiftProduct_eq, scatteringTrialLiftProductDifferential]
  apply HasFDerivAt.fderiv
  apply HasFDerivAt.finsetProd
  intro p _
  let A := trialPairDisplacement b p
  let F (x : Fin 3 → ℝ) := scatteringTrialPeriodicPair b.side f (projectScatteringDisplacement b.side x)
  have hD := fderiv_scatteringTrialPeriodicPair_lift b.side hR hf hCore hTail (A Y)
  have hDiff : DifferentiableAt ℝ F (A Y) := hLift (A Y)
  have h := hDiff.hasFDerivAt.comp Y A.hasFDerivAt
  change fderiv ℝ F (A Y) = _ at hD
  rw [hD, ContinuousLinearMap.smul_comp] at h
  exact h

/-- Scalar convergence and an eventual uniform derivative bound imply
pointwise convergence of the lifted pair product and its differential,
with a uniform bound on the latter in every fixed particle sector. -/
theorem scatteringTrialLiftProduct_limits (b : Box) {R : ℝ} (hR : R < b.side.val / 2)
    (f : ℕ → ℝ → ℝ) (fLimit gLimit : ℝ → ℝ)
    (hDiff : ∀ k, Differentiable ℝ (f k))
    (hCore : ∀ k, f k =ᶠ[𝓝 0] fun _ ↦ f k 0)
    (hTail : ∀ k r, R < r → f k r = 1)
    (hLift : ∀ k, Differentiable ℝ
      (fun x : Fin 3 → ℝ ↦ scatteringTrialPeriodicPair b.side (f k) (projectScatteringDisplacement b.side x)))
    (hRange : ∀ k r, 0 ≤ r → f k r ∈ Icc (0 : ℝ) 1)
    (hVal : ∀ r, 0 ≤ r → Tendsto (fun k ↦ f k r) atTop (𝓝 (fLimit r)))
    (hDeriv : ∀ r, 0 ≤ r → Tendsto (fun k ↦ deriv (f k) r) atTop (𝓝 (gLimit r)))
    (hBound : ∃ C : ℝ, ∀ᶠ k in atTop, ∀ r, 0 ≤ r → ‖deriv (f k) r‖ ≤ C) :
    (∀ Y : LiftedConfiguration b, Tendsto (fun k ↦ scatteringTrialFactor (scatteringTrialPeriodicPair b.side (f k))
      (projectConfiguration b Y)) atTop
        (𝓝 (scatteringTrialFactor (scatteringTrialPeriodicPair b.side fLimit) (projectConfiguration b Y)))) ∧
      (∀ Y : LiftedConfiguration b, Tendsto (fun k ↦ fderiv ℝ (fun Z ↦ scatteringTrialFactor
        (scatteringTrialPeriodicPair b.side (f k)) (projectConfiguration b Z)) Y) atTop
          (𝓝 (scatteringTrialLiftProductDifferential b fLimit gLimit Y))) ∧
      (∃ B : ℝ, ∀ᶠ k in atTop, ∀ Y : LiftedConfiguration b,
        ‖fderiv ℝ (fun Z ↦ scatteringTrialFactor (scatteringTrialPeriodicPair b.side (f k))
          (projectConfiguration b Z)) Y‖ ≤ B) := by
  have hEq (k : ℕ) := fderiv_trialLiftProduct b hR (hDiff k) (hCore k) (hTail k) (hLift k)
  refine ⟨?_, ?_, ?_⟩
  · intro Y
    simp_rw [trialLiftProduct_eq]
    exact tendsto_finsetProd _ (fun _ _ ↦ hVal _ (Real.sqrt_nonneg _))
  · intro Y
    simp_rw [hEq, scatteringTrialLiftProductDifferential]
    apply tendsto_finsetSum
    intro p _
    exact (tendsto_finsetProd _ (fun _ _ ↦ hVal _ (Real.sqrt_nonneg _))).smul
      ((hDeriv _ (Real.sqrt_nonneg _)).smul tendsto_const_nhds)
  · obtain ⟨C, hC⟩ := hBound
    let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
    refine ⟨∑ p ∈ scatteringTrialPairs (Fin b.particles), C * (‖E‖ * ‖trialPairDisplacement b p‖), ?_⟩
    filter_upwards [hC] with k hk
    intro Y
    rw [hEq, scatteringTrialLiftProductDifferential]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    let A := trialPairDisplacement b p
    let r := torusDistance b.side (projectScatteringDisplacement b.side (A Y)) 0
    have hW : (∏ q ∈ (scatteringTrialPairs (Fin b.particles)).erase p, trialLiftPair b (f k) q Y) ∈
        Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun _ _ ↦ (hRange k _ (Real.sqrt_nonneg _)).1,
        Finset.prod_le_one₀ (fun _ _ ↦ (hRange k _ (Real.sqrt_nonneg _)).1)
          (fun _ _ ↦ (hRange k _ (Real.sqrt_nonneg _)).2)⟩
    have hD : ‖trialLiftPairDifferential b (deriv (f k)) p Y‖ ≤ C * (‖E‖ * ‖A‖) := by
      rw [trialLiftPairDifferential, norm_smul]
      exact mul_le_mul (hk r (Real.sqrt_nonneg _)) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_scatteringTrialLocalRadialDifferential_le b.side (A Y)) (norm_nonneg _)))
        (norm_nonneg _) ((norm_nonneg _).trans (hk r (Real.sqrt_nonneg _)))
    rw [norm_smul, Real.norm_of_nonneg hW.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hW.2).trans hD

end
end BoseEinstein
