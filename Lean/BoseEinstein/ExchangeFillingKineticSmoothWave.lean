import BoseEinstein.ExchangeFillingKineticWave

/-!
# Smooth kinetic density of the labelled exchange
-/

namespace BoseEinstein

open scoped BigOperators ContDiff

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem hasDerivAt_exchangePositionUpdate
    (x : (ι × κ) → ℝ) (p : ι × κ) :
    HasDerivAt (fun y ↦ Function.update x p y) (Pi.single p 1) (x p) := by
  have h := (((hasDerivAt_id' (x p)).sub_const (x p)).smul_const
    (Pi.single p (1 : ℝ))).const_add x
  convert h using 1
  · funext y q
    by_cases hq : q = p
    · subst q
      simp [Pi.add_apply]
    · simp [Function.update_of_ne hq, Pi.single_eq_of_ne hq]
  · exact (one_smul ℝ (Pi.single p 1 : (ι × κ) → ℝ)).symm

private theorem hasDerivAt_exchangePositionComp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ((ι × κ) → ℝ) → E}
    (x : (ι × κ) → ℝ) (p : ι × κ) (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun y ↦ f (Function.update x p y))
      (fderiv ℝ f x (Pi.single p 1)) (x p) := by
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x p (x p)) := by
    rw [Function.update_eq_self]
    exact (hf.differentiable (by norm_num) x).hasFDerivAt
  exact hf'.comp_hasDerivAt (x p) (hasDerivAt_exchangePositionUpdate x p)

omit [DecidableEq ι] [DecidableEq κ] in
private theorem contDiff_exchangeAngleOnPosition (φ : ι → (κ → ℝ) → ℝ)
    (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (i : ι) :
    ContDiff ℝ 1 (fun x : (ι × κ) → ℝ ↦ φ i (fun k ↦ x (i, k))) :=
  (hφ i).comp (contDiff_pi.2 fun k ↦ contDiff_apply ℝ ℝ (i, k))

/-- For continuously differentiable inputs, the exact exchange density
can be written entirely in terms of the Cartesian Fréchet derivatives. -/
theorem localExchangeScreenedPositionKinetic_eq_of_contDiff
    (φ : ι → (κ → ℝ) → ℝ) (θ : ((ι × κ) → ℝ) → (ι → Bool) → ι → ℝ)
    (ψ : ((ι × κ) → ℝ) → (ι → Bool) → ℂ) (j : ℕ)
    (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hθ : ∀ s a, ContDiff ℝ 1 (fun x ↦ θ x s a))
    (hψ : ∀ s, ContDiff ℝ 1 (fun x ↦ ψ x s))
    (hFixed : ∀ x s, localExchangePhysicalCount s ≠ j → ψ x s = 0) (x : (ι × κ) → ℝ) :
    localExchangeScreenedPositionKinetic φ θ ψ x =
      (∑ p : ι × κ, ∑ s, ‖fderiv ℝ (fun y ↦ ψ y s) x (Pi.single p 1)‖ ^ 2) +
      localExchangeScreeningPositionCost
        (fun p s a ↦ fderiv ℝ (fun y ↦ θ y s a) x (Pi.single p 1)) (ψ x) +
      localExchangeRotationPositionCost (θ x)
        (fun p ↦ fderiv ℝ (fun y ↦ φ p.1 (fun k ↦ y (p.1, k))) x (Pi.single p 1)) (ψ x) :=
  localExchangeScreenedPositionKinetic_eq φ θ ψ x _ _ _ j
    (fun p ↦ hasDerivAt_exchangePositionComp x p (contDiff_exchangeAngleOnPosition φ hφ p.1))
    (fun p s a ↦ hasDerivAt_exchangePositionComp x p (hθ s a))
    (fun p s ↦ hasDerivAt_exchangePositionComp x p (hψ s)) hFixed

/-- On the smooth form core the joint kinetic density is continuous.
Consequently its measurability follows from the chart and input waves. -/
theorem continuous_localExchangeScreenedPositionKinetic
    (φ : ι → (κ → ℝ) → ℝ) (θ : ((ι × κ) → ℝ) → (ι → Bool) → ι → ℝ)
    (ψ : ((ι × κ) → ℝ) → (ι → Bool) → ℂ) (j : ℕ)
    (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hθ : ∀ s a, ContDiff ℝ 1 (fun x ↦ θ x s a))
    (hψ : ∀ s, ContDiff ℝ 1 (fun x ↦ ψ x s))
    (hFixed : ∀ x s, localExchangePhysicalCount s ≠ j → ψ x s = 0) :
    Continuous (localExchangeScreenedPositionKinetic φ θ ψ) := by
  have hPartial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ((ι × κ) → ℝ) → E}
      (p : ι × κ) (hf : ContDiff ℝ 1 f) :
      Continuous (fun x ↦ fderiv ℝ f x (Pi.single p 1)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  change Continuous (fun x ↦ localExchangeScreenedPositionKinetic φ θ ψ x)
  simp_rw [localExchangeScreenedPositionKinetic_eq_of_contDiff φ θ ψ j hφ hθ hψ hFixed,
    localExchangeScreeningPositionCost, localExchangeRotationPositionCost]
  refine ((continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun s _ ↦
    ((hPartial p (hψ s)).norm).pow 2).add ?_).add ?_
  · exact continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun s _ ↦
      (continuous_finsetSum _ fun a _ ↦ (hPartial p (hθ s a)).pow 2).mul
        ((hψ s).continuous.norm.pow 2)
  · exact continuous_finsetSum _ fun p _ ↦
      ((hPartial p (contDiff_exchangeAngleOnPosition φ hφ p.1)).pow 2).mul
        (continuous_finsetSum _ fun s _ ↦ ((Real.continuous_cos.comp (hθ s p.1).continuous).pow 2).mul
          ((hψ s).continuous.norm.pow 2))

end
end BoseEinstein
