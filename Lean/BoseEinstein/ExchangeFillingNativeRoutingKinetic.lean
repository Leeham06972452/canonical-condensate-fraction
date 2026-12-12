import BoseEinstein.ExchangeFillingNativeRotationMatrix

/-! Exact global kinetic balance for the native screening step. -/

namespace BoseEinstein

open scoped BigOperators
noncomputable section

open private exchangeFillingNativeRoutingValue_eq_screened
  from BoseEinstein.ExchangeFillingNativeRotationMatrix
open private hasDerivAt_exchangePositionComp from BoseEinstein.ExchangeFillingKineticSmoothWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

/-- Read the native screened representative in the fixed input species
assignment. Incompatible routes have zero mass. -/
def exchangeFillingNativeScreenedPositionAmplitude
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ) (U : (ι → Torus L ⊕ Torus M) → ℂ)
    (s d : ι → Bool) (X : (ι × Fin 3) → ℝ) : ℂ :=
  if ExchangeFillingCompatibleRoute d s then
    exchangeFillingNativeRoutingValue θ U
      (exchangeFillingChartConfiguration o p (fun i k ↦ X (i, k)) d s)
  else 0

/-- The native screening step has the exact full Cartesian derivative
balance in every input species assignment, with no chart membership
restriction on any coordinate. -/
theorem exchangeFillingNativeRoutingKinetic_eq
    (θ : ι → (ι → Torus L ⊕ Torus M) → ℝ)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (hθ : ExchangeFillingScreenAnglesSmooth o p θ)
    (U : (ι → Torus L ⊕ Torus M) → ℂ) (hU : ExchangeFillingInputSmooth o p U)
    (s : ι → Bool) (X : (ι × Fin 3) → ℝ) :
    let x (Z : (ι × Fin 3) → ℝ) := fun i ↦ exchangeFillingInputProject o p (s i) (fun k ↦ Z (i, k))
    (∑ j : ι × Fin 3, ∑ d : ι → Bool,
      ‖deriv (fun y ↦ exchangeFillingNativeScreenedPositionAmplitude o p θ U s d
        (Function.update X j y)) (X j)‖ ^ 2) =
      (∑ j : ι × Fin 3, ‖fderiv ℝ (fun Z ↦ U (x Z)) X (Pi.single j 1)‖ ^ 2) +
        (∑ j : ι × Fin 3, ∑ a : ι,
          fderiv ℝ (fun Z ↦ θ a (x Z)) X (Pi.single j 1) ^ 2) * ‖U (x X)‖ ^ 2 := by
  let x (Z : (ι × Fin 3) → ℝ) := fun i ↦ exchangeFillingInputProject o p (s i) (fun k ↦ Z (i, k))
  let Ψ (Z : (ι × Fin 3) → ℝ) := U (x Z)
  let Θ (a : ι) (Z : (ι × Fin 3) → ℝ) := θ a (x Z)
  have hNest : ContDiff ℝ 1 (fun Z : (ι × Fin 3) → ℝ ↦ fun i k ↦ Z (i, k)) :=
    contDiff_pi.2 fun i ↦ contDiff_pi.2 fun k ↦ contDiff_apply ℝ ℝ (i, k)
  have hPsi : ContDiff ℝ 1 Ψ := ((hU s).of_le (by simp)).comp hNest
  have hTheta a : ContDiff ℝ 1 (Θ a) := ((hθ s a).of_le (by simp)).comp hNest
  have hOne (j : ι × Fin 3) :
      (∑ d : ι → Bool, ‖deriv (fun y ↦ exchangeFillingNativeScreenedPositionAmplitude o p θ U s d
        (Function.update X j y)) (X j)‖ ^ 2) =
        ‖fderiv ℝ Ψ X (Pi.single j 1)‖ ^ 2 +
        (∑ a : ι, fderiv ℝ (Θ a) X (Pi.single j 1) ^ 2) * ‖Ψ X‖ ^ 2 := by
    have hPoint (d : ι → Bool) (Z : (ι × Fin 3) → ℝ) :
        exchangeFillingNativeScreenedPositionAmplitude o p θ U s d Z =
          exchangeScreenAssignmentAmplitude (fun a ↦ Θ a Z) d • Ψ Z :=
      (exchangeFillingNativeRoutingValue_eq_screened o p θ hPhysical U (fun i k ↦ Z (i, k)) d s).symm
    simp_rw [hPoint]
    have h := sum_deriv_exchangeScreenRoutedWave_norm_sq
      (fun a y ↦ Θ a (Function.update X j y))
      (fun a ↦ fderiv ℝ (Θ a) X (Pi.single j 1))
      (fun y ↦ Ψ (Function.update X j y)) (X j)
      (fderiv ℝ Ψ X (Pi.single j 1)) (hasDerivAt_exchangePositionComp X j hPsi)
      (fun a ↦ hasDerivAt_exchangePositionComp X j (hTheta a))
    rwa [Function.update_eq_self] at h
  dsimp only
  simp_rw [hOne, Finset.sum_add_distrib, ← Finset.sum_mul]
  rfl

end
end BoseEinstein
