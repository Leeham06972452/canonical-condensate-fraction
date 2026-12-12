import BoseEinstein.LocalParticleExchangeKinetic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Kinetic cost in labelled position coordinates

The exchange angle at a particle depends only on that particle's
position. The sum over position derivatives therefore adds the angular
gradient squared at each label. A bound supported on a spatial region
charges only the particle count in that region.
-/

namespace BoseEinstein

open MeasureTheory

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Apply the position-dependent species rotation to a labelled wave. -/
def localExchangePositionAmplitude (angle : ι → (κ → ℝ) → ℝ)
    (ψ : ((ι × κ) → ℝ) → (ι → Bool) → ℂ) (x : (ι × κ) → ℝ) (r : ι → Bool) : ℂ :=
  localExchangeAmplitude (fun i ↦ angle i (fun k ↦ x (i, k))) (ψ x) r

variable [Fintype κ] [DecidableEq κ]

/-- The position-coordinate kinetic sum after rotation. Each angular
derivative contributes its square times the input position density. -/
theorem sum_localExchangePositionAmplitude_deriv_norm_sq_fixedNumber
    (angle : ι → (κ → ℝ) → ℝ) (ψ : ((ι × κ) → ℝ) → (ι → Bool) → ℂ)
    (x : (ι × κ) → ℝ) (dAngle : ι × κ → ℝ) (dψ : (ι × κ) → (ι → Bool) → ℂ) (j : ℕ)
    (hAngle : ∀ p : ι × κ, HasDerivAt
      (fun y ↦ angle p.1 (fun k ↦ Function.update x p y (p.1, k))) (dAngle p) (x p))
    (hψ : ∀ p s, HasDerivAt (fun y ↦ ψ (Function.update x p y) s) (dψ p s) (x p))
    (hFixed : ∀ y s, localExchangePhysicalCount s ≠ j → ψ y s = 0) :
    (∑ p : ι × κ, ∑ r, ‖deriv (fun y ↦ localExchangePositionAmplitude angle ψ
        (Function.update x p y) r) (x p)‖ ^ 2) =
      (∑ p : ι × κ, ∑ s, ‖dψ p s‖ ^ 2) + (∑ p : ι × κ, dAngle p ^ 2) * ∑ s, ‖ψ x s‖ ^ 2 := by
  let θ (i : ι) := angle i (fun k ↦ x (i, k))
  have hAngles (p : ι × κ) (y : ℝ) :
      (fun i ↦ angle i (fun k ↦ Function.update x p y (i, k))) =
        Function.update θ p.1 (angle p.1 (fun k ↦ Function.update x p y (p.1, k))) := by
    funext i
    by_cases hi : i = p.1
    · subst i
      simp
    · rw [Function.update_of_ne hi]
      apply congrArg (angle i)
      funext k
      exact Function.update_of_ne (fun h ↦ hi (congrArg Prod.fst h)) _ _
  have hOne (p : ι × κ) :
      (∑ r, ‖deriv (fun y ↦ localExchangePositionAmplitude angle ψ
        (Function.update x p y) r) (x p)‖ ^ 2) =
      (∑ s, ‖dψ p s‖ ^ 2) + dAngle p ^ 2 * ∑ s, ‖ψ x s‖ ^ 2 := by
    have hDerivative := sum_deriv_localExchangeAmplitude_norm_sq_fixedNumber θ p.1 (hAngle p)
      (fun y ↦ ψ (Function.update x p y)) (dψ p) j (hψ p) (fun y ↦ hFixed (Function.update x p y))
    simp only [localExchangePositionAmplitude, hAngles]
    simpa using hDerivative
  simp_rw [hOne, Finset.sum_add_distrib, ← Finset.sum_mul]

omit [DecidableEq κ] in
/-- If the angle derivatives vanish off a set of labels and each squared
coordinate derivative is bounded by `M`, the squared angular gradient
sum is bounded by `M` times the number of affected coordinates. -/
theorem sum_localExchangeAngle_deriv_sq_le_card (active : Finset ι) (dAngle : ι × κ → ℝ) (M : ℝ)
    (hAngle : ∀ p, dAngle p ^ 2 ≤ if p.1 ∈ active then M else 0) :
    (∑ p : ι × κ, dAngle p ^ 2) ≤ (Fintype.card κ : ℝ) * M * active.card := by
  calc
    _ ≤ ∑ p : ι × κ, if p.1 ∈ active then M else 0 := Finset.sum_le_sum (fun p _ ↦ hAngle p)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have hInner (i : ι) : (∑ _ : κ, if i ∈ active then M else 0) =
          if i ∈ active then (Fintype.card κ : ℝ) * M else 0 := by
        by_cases hi : i ∈ active
        · simp [hi, nsmul_eq_mul]
        · simp [hi]
      have hFiltered : (Finset.univ.filter fun i : ι ↦ i ∈ active) = active := by
        ext i
        simp
      simp_rw [hInner]
      rw [← Finset.sum_filter, hFiltered, Finset.sum_const, nsmul_eq_mul]
      ring

/-- Sum of squared coordinate derivatives of the rotated wave. -/
def localExchangePositionKinetic (angle : ι → (κ → ℝ) → ℝ)
    (ψ : ((ι × κ) → ℝ) → (ι → Bool) → ℂ) (x : (ι × κ) → ℝ) : ℝ :=
  ∑ p : ι × κ, ∑ r, ‖deriv (fun y ↦ localExchangePositionAmplitude angle ψ
    (Function.update x p y) r) (x p)‖ ^ 2

/-- An angular gradient supported on local labels charges their expected
number. With three spatial coordinates and derivative bound `C / K`,
the kinetic correction is at most `3 * (C / K)²` times that count. -/
theorem integral_localExchangePositionKinetic_le_localCount
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → (ι × κ) → ℝ)
    (angle : ι → (κ → ℝ) → ℝ) (ψ : ((ι × κ) → ℝ) → (ι → Bool) → ℂ)
    (dAngle : Ω → ι × κ → ℝ) (dψ : Ω → (ι × κ) → (ι → Bool) → ℂ)
    (active : Ω → Finset ι) (M : ℝ) (j : ℕ)
    (hFixed : ∀ y s, localExchangePhysicalCount s ≠ j → ψ y s = 0)
    (hAngle : ∀ᵐ ω ∂μ, ∀ p : ι × κ, HasDerivAt
      (fun y ↦ angle p.1 (fun k ↦ Function.update (X ω) p y (p.1, k)))
      (dAngle ω p) (X ω p))
    (hψ : ∀ᵐ ω ∂μ, ∀ p s, HasDerivAt (fun y ↦ ψ (Function.update (X ω) p y) s)
      (dψ ω p s) (X ω p))
    (hLocal : ∀ᵐ ω ∂μ, ∀ p, dAngle ω p ^ 2 ≤ if p.1 ∈ active ω then M else 0)
    (hInput : Integrable (fun ω ↦ ∑ p : ι × κ, ∑ s, ‖dψ ω p s‖ ^ 2) μ)
    (hCount : Integrable (fun ω ↦ ((active ω).card : ℝ) * ∑ s, ‖ψ (X ω) s‖ ^ 2) μ)
    (hMeas : AEStronglyMeasurable (fun ω ↦ localExchangePositionKinetic angle ψ (X ω)) μ) :
    (∫ ω, localExchangePositionKinetic angle ψ (X ω) ∂μ) ≤
      (∫ ω, ∑ p : ι × κ, ∑ s, ‖dψ ω p s‖ ^ 2 ∂μ) +
        (Fintype.card κ : ℝ) * M * (∫ ω, ((active ω).card : ℝ) * ∑ s, ‖ψ (X ω) s‖ ^ 2 ∂μ) := by
  let E (ω : Ω) : ℝ := ∑ p : ι × κ, ∑ s, ‖dψ ω p s‖ ^ 2
  let count (ω : Ω) : ℝ := (active ω).card * ∑ s, ‖ψ (X ω) s‖ ^ 2
  let C : ℝ := (Fintype.card κ : ℝ) * M
  have hComparison : ∀ᵐ ω ∂μ, localExchangePositionKinetic angle ψ (X ω) ≤ E ω + C * count ω := by
    filter_upwards [hAngle, hψ, hLocal] with ω ha hw hl
    rw [localExchangePositionKinetic,
      sum_localExchangePositionAmplitude_deriv_norm_sq_fixedNumber
        angle ψ (X ω) (dAngle ω) (dψ ω) j ha hw hFixed]
    refine add_le_add (le_refl (E ω)) ?_
    have hD := sum_localExchangeAngle_deriv_sq_le_card (active ω) (dAngle ω) M hl
    have hP : 0 ≤ ∑ s, ‖ψ (X ω) s‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simpa only [C, count, mul_assoc] using mul_le_mul_of_nonneg_right hD hP
  have hBound : Integrable (fun ω ↦ E ω + C * count ω) μ := hInput.add (hCount.const_mul C)
  have hOut : Integrable (fun ω ↦ localExchangePositionKinetic angle ψ (X ω)) μ :=
    hBound.mono' hMeas <| hComparison.mono fun ω h ↦ by
      have hNonneg : 0 ≤ localExchangePositionKinetic angle ψ (X ω) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      simpa only [Real.norm_of_nonneg hNonneg] using h
  calc
    _ ≤ ∫ ω, (E ω + C * count ω) ∂μ := integral_mono_ae hOut hBound hComparison
    _ = _ := by rw [integral_add hInput (hCount.const_mul C), integral_const_mul]

end
end BoseEinstein
