import BoseEinstein.LocalExchangeScreeningKinetic
import BoseEinstein.LocalParticleExchangePositionKinetic

/-!
# Kinetic balance after proximity routing and species rotation

The discarded assignment is kept as a separate output label. Inside each
assignment the rotation has zero angle on discarded coordinates, so its
kinetic cost is weighted by the retained one-particle probability.
-/

namespace BoseEinstein

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The routed wave at a fixed configuration, resolved by the discarded
labels and by the physical and auxiliary assignment. -/
def localExchangeScreenedWave (θ : (ι → Bool) → ι → ℝ) (ψ : (ι → Bool) → ℂ)
    (discarded s : ι → Bool) : ℂ :=
  exchangeScreenAssignmentAmplitude (θ s) discarded • ψ s

/-- The probability that the indicated label remains available to the
species rotation is its squared cosine factor. -/
theorem sum_exchangeScreenAssignmentAmplitude_retained (θ : ι → ℝ) (i : ι) :
    (∑ discarded : ι → Bool, if discarded i then 0 else
      exchangeScreenAssignmentAmplitude θ discarded ^ 2) = Real.cos (θ i) ^ 2 := by
  have hSplit (discarded : ι → Bool) :
      (if discarded i then 0 else exchangeScreenAssignmentAmplitude θ discarded ^ 2) +
        (if discarded i then exchangeScreenAssignmentAmplitude θ discarded ^ 2 else 0) =
      exchangeScreenAssignmentAmplitude θ discarded ^ 2 := by
    cases discarded i <;> simp
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun discarded _ ↦ hSplit discarded)
  rw [Finset.sum_add_distrib, sum_exchangeScreenAssignmentAmplitude_sq] at h
  simp_rw [exchangeScreenAssignmentAmplitude_sq] at h
  rw [sum_cuttingLabelProbability_fixed] at h
  simpa only [exchangeScreenAssignmentAmplitude_sq] using
    (show (∑ discarded : ι → Bool, if discarded i then 0 else
      cuttingLabelProbability (fun a ↦ Real.sin (θ a) ^ 2) discarded) =
      Real.cos (θ i) ^ 2 by linarith only [h, Real.sin_sq_add_cos_sq (θ i)])

private theorem sum_localExchangeScreenedWave_retained_norm_sq
    (θ : (ι → Bool) → ι → ℝ) (ψ : (ι → Bool) → ℂ) (i : ι) :
    (∑ discarded : ι → Bool, if discarded i then 0 else
      ∑ s, ‖localExchangeScreenedWave θ ψ discarded s‖ ^ 2) =
      ∑ s, Real.cos (θ s i) ^ 2 * ‖ψ s‖ ^ 2 := by
  simp only [localExchangeScreenedWave, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hTerm (discarded : ι → Bool) :
      (if discarded i then 0 else ∑ s, exchangeScreenAssignmentAmplitude (θ s) discarded ^ 2 * ‖ψ s‖ ^ 2) =
        ∑ s, (if discarded i then 0 else exchangeScreenAssignmentAmplitude (θ s) discarded ^ 2) * ‖ψ s‖ ^ 2 := by
    cases discarded i <;> simp
  simp_rw [hTerm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_exchangeScreenAssignmentAmplitude_retained]

/-- Along one position coordinate, screening contributes the full
squared gradient of every screening angle. The rotation at the changed
label contributes its squared angle derivative weighted by survival.
The fixed physical number eliminates the rotation cross term in every
discarded assignment. -/
theorem sum_deriv_localExchangeScreenedRotation_norm_sq
    (φ : ι → ℝ) (i : ι) (g : ℝ → ℝ) (θ : (ι → Bool) → ι → ℝ → ℝ)
    (ψ : ℝ → (ι → Bool) → ℂ) (t dφ : ℝ) (dθ : (ι → Bool) → ι → ℝ)
    (dψ : (ι → Bool) → ℂ) (j : ℕ) (hφ : HasDerivAt g dφ t)
    (hθ : ∀ s a, HasDerivAt (θ s a) (dθ s a) t)
    (hψ : ∀ s, HasDerivAt (fun y ↦ ψ y s) (dψ s) t)
    (hFixed : ∀ y s, localExchangePhysicalCount s ≠ j → ψ y s = 0) :
    (∑ discarded : ι → Bool, ∑ r, ‖deriv (fun y ↦ localExchangeAmplitude
      (fun a ↦ if discarded a then 0 else Function.update φ i (g y) a)
      (localExchangeScreenedWave (fun s a ↦ θ s a y) (ψ y) discarded) r) t‖ ^ 2) =
      (∑ s, ‖dψ s‖ ^ 2) +
        (∑ s, (∑ a, dθ s a ^ 2) * ‖ψ t s‖ ^ 2) +
        dφ ^ 2 * ∑ s, Real.cos (θ s i t) ^ 2 * ‖ψ t s‖ ^ 2 := by
  let routed (discarded : ι → Bool) (y : ℝ) :=
    localExchangeScreenedWave (fun s a ↦ θ s a y) (ψ y) discarded
  have hRouted (discarded s : ι → Bool) : DifferentiableAt ℝ (fun y ↦ routed discarded y s) t := by
    have hComponent (a : ι) (_ : a ∈ Finset.univ) : DifferentiableAt ℝ
        (fun y ↦ if discarded a then Real.sin (θ s a y) else Real.cos (θ s a y)) t := by
      cases discarded a
      · simpa only [Bool.false_eq_true, ite_false] using (hθ s a).cos.differentiableAt
      · simpa only [ite_true] using (hθ s a).sin.differentiableAt
    have hAmplitude : DifferentiableAt ℝ
        (fun y ↦ exchangeScreenAssignmentAmplitude (fun a ↦ θ s a y) discarded) t := by
      simpa only [exchangeScreenAssignmentAmplitude] using DifferentiableAt.fun_finsetProd hComponent
    exact hAmplitude.smul (hψ s).differentiableAt
  have hRotate (discarded : ι → Bool) :
      (∑ r, ‖deriv (fun y ↦ localExchangeAmplitude
        (fun a ↦ if discarded a then 0 else Function.update φ i (g y) a)
        (routed discarded y) r) t‖ ^ 2) =
        (∑ s, ‖deriv (fun y ↦ routed discarded y s) t‖ ^ 2) +
        dφ ^ 2 * (if discarded i then 0 else ∑ s, ‖routed discarded t s‖ ^ 2) := by
    have hAngles (y : ℝ) : (fun a ↦ if discarded a then 0 else Function.update φ i (g y) a) =
        Function.update (fun a ↦ if discarded a then 0 else φ a) i
          (if discarded i then 0 else g y) := by
      funext a
      by_cases ha : a = i
      · subst a
        simp
      · rw [Function.update_of_ne ha, Function.update_of_ne ha]
    have hDerivative : HasDerivAt (fun y ↦ if discarded i then 0 else g y)
        (if discarded i then 0 else dφ) t := by
      cases discarded i
      · simpa only [Bool.false_eq_true, ite_false] using hφ
      · simpa only [ite_true] using hasDerivAt_const t (0 : ℝ)
    simp_rw [hAngles]
    rw [sum_deriv_localExchangeAmplitude_norm_sq_fixedNumber _ i hDerivative
      (routed discarded) _ j (fun s ↦ (hRouted discarded s).hasDerivAt)
      (fun y s hs ↦ by simp [routed, localExchangeScreenedWave, hFixed y s hs])]
    cases discarded i <;> simp
  change (∑ discarded : ι → Bool, ∑ r, ‖deriv (fun y ↦ localExchangeAmplitude
    (fun a ↦ if discarded a then 0 else Function.update φ i (g y) a)
    (routed discarded y) r) t‖ ^ 2) = _
  simp_rw [hRotate, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_localExchangeScreenedWave_retained_norm_sq (fun s a ↦ θ s a t) (ψ t) i]
  congr 1
  rw [Finset.sum_comm]
  have hScreen (s : ι → Bool) : (∑ discarded : ι → Bool,
      ‖deriv (fun y ↦ routed discarded y s) t‖ ^ 2) =
      ‖dψ s‖ ^ 2 + (∑ a, dθ s a ^ 2) * ‖ψ t s‖ ^ 2 :=
    sum_deriv_exchangeScreenRoutedWave_norm_sq (θ s) (dθ s) (fun y ↦ ψ y s) t
      (dψ s) (hψ s) (hθ s)
  simp_rw [hScreen, Finset.sum_add_distrib]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The output in each discarded assignment after the position-dependent
rotation. Each discarded coordinate sees the identity rotation. -/
def localExchangeScreenedPositionAmplitude (φ : ι → (κ → ℝ) → ℝ)
    (θ : ((ι × κ) → ℝ) → (ι → Bool) → ι → ℝ)
    (ψ : ((ι × κ) → ℝ) → (ι → Bool) → ℂ) (x : (ι × κ) → ℝ)
    (discarded r : ι → Bool) : ℂ :=
  localExchangeAmplitude (fun i ↦ if discarded i then 0 else φ i (fun k ↦ x (i, k)))
    (localExchangeScreenedWave (θ x) (ψ x) discarded) r

/-- The coordinate kinetic density of the full screened and rotated wave. -/
def localExchangeScreenedPositionKinetic (φ : ι → (κ → ℝ) → ℝ)
    (θ : ((ι × κ) → ℝ) → (ι → Bool) → ι → ℝ)
    (ψ : ((ι × κ) → ℝ) → (ι → Bool) → ℂ) (x : (ι × κ) → ℝ) : ℝ :=
  ∑ p : ι × κ, ∑ discarded : ι → Bool, ∑ r,
    ‖deriv (fun y ↦ localExchangeScreenedPositionAmplitude φ θ ψ
      (Function.update x p y) discarded r) (x p)‖ ^ 2

/-- The screening contribution is the squared full gradient of each
screening angle, averaged against its input species density. -/
def localExchangeScreeningPositionCost (dθ : (ι × κ) → (ι → Bool) → ι → ℝ)
    (ψ : (ι → Bool) → ℂ) : ℝ :=
  ∑ p : ι × κ, ∑ s, (∑ a, dθ p s a ^ 2) * ‖ψ s‖ ^ 2

/-- The rotation contribution is the squared angle gradient multiplied
by the physical and retained auxiliary density. -/
def localExchangeRotationPositionCost (θ : (ι → Bool) → ι → ℝ) (dφ : ι × κ → ℝ)
    (ψ : (ι → Bool) → ℂ) : ℝ :=
  ∑ p : ι × κ, dφ p ^ 2 * ∑ s, Real.cos (θ s p.1) ^ 2 * ‖ψ s‖ ^ 2

/-- Summing the directional identities gives the input kinetic density
and the two exact angular costs. -/
theorem localExchangeScreenedPositionKinetic_eq
    (φ : ι → (κ → ℝ) → ℝ) (θ : ((ι × κ) → ℝ) → (ι → Bool) → ι → ℝ)
    (ψ : ((ι × κ) → ℝ) → (ι → Bool) → ℂ) (x : (ι × κ) → ℝ)
    (dφ : ι × κ → ℝ) (dθ : (ι × κ) → (ι → Bool) → ι → ℝ)
    (dψ : (ι × κ) → (ι → Bool) → ℂ) (j : ℕ)
    (hφ : ∀ p : ι × κ, HasDerivAt
      (fun y ↦ φ p.1 (fun k ↦ Function.update x p y (p.1, k))) (dφ p) (x p))
    (hθ : ∀ p s a, HasDerivAt (fun y ↦ θ (Function.update x p y) s a) (dθ p s a) (x p))
    (hψ : ∀ p s, HasDerivAt (fun y ↦ ψ (Function.update x p y) s) (dψ p s) (x p))
    (hFixed : ∀ y s, localExchangePhysicalCount s ≠ j → ψ y s = 0) :
    localExchangeScreenedPositionKinetic φ θ ψ x =
      (∑ p : ι × κ, ∑ s, ‖dψ p s‖ ^ 2) + localExchangeScreeningPositionCost dθ (ψ x) +
        localExchangeRotationPositionCost (θ x) dφ (ψ x) := by
  let φ₀ (a : ι) := φ a (fun k ↦ x (a, k))
  have hOne (p : ι × κ) : (∑ discarded : ι → Bool, ∑ r,
      ‖deriv (fun y ↦ localExchangeScreenedPositionAmplitude φ θ ψ
        (Function.update x p y) discarded r) (x p)‖ ^ 2) =
      (∑ s, ‖dψ p s‖ ^ 2) + (∑ s, (∑ a, dθ p s a ^ 2) * ‖ψ x s‖ ^ 2) +
        dφ p ^ 2 * ∑ s, Real.cos (θ x s p.1) ^ 2 * ‖ψ x s‖ ^ 2 := by
    let g (y : ℝ) := φ p.1 (fun k ↦ Function.update x p y (p.1, k))
    have hAngle (y : ℝ) (a : ι) : φ a (fun k ↦ Function.update x p y (a, k)) =
        Function.update φ₀ p.1 (g y) a := by
      by_cases ha : a = p.1
      · subst a
        simp [g]
      · rw [Function.update_of_ne ha]
        apply congrArg (φ a)
        funext k
        exact Function.update_of_ne (fun h ↦ ha (congrArg Prod.fst h)) _ _
    have h := sum_deriv_localExchangeScreenedRotation_norm_sq φ₀ p.1 g
      (fun s a y ↦ θ (Function.update x p y) s a) (fun y ↦ ψ (Function.update x p y))
      (x p) (dφ p) (dθ p) (dψ p) j (hφ p) (hθ p) (hψ p)
      (fun y ↦ hFixed (Function.update x p y))
    simpa only [localExchangeScreenedPositionAmplitude, hAngle, Function.update_eq_self] using h
  simp_rw [localExchangeScreenedPositionKinetic, hOne, Finset.sum_add_distrib,
    localExchangeScreeningPositionCost, localExchangeRotationPositionCost]

omit [DecidableEq κ] in
/-- A collision-count bound for the full gradient of every input species
assignment gives an input-density-weighted screening cost. -/
theorem localExchangeScreeningPositionCost_le
    (dθ : (ι × κ) → (ι → Bool) → ι → ℝ) (ψ : (ι → Bool) → ℂ)
    (collisionCount : (ι → Bool) → ℝ) (M : ℝ)
    (hScreen : ∀ s, (∑ p : ι × κ, ∑ a, dθ p s a ^ 2) ≤ M * collisionCount s) :
    localExchangeScreeningPositionCost dθ ψ ≤ M * ∑ s, collisionCount s * ‖ψ s‖ ^ 2 := by
  unfold localExchangeScreeningPositionCost
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hScreen s) (sq_nonneg _)

omit [DecidableEq κ] in
/-- A rotation gradient supported on a set of particle labels charges at
most the total count there, including labels removed by screening. -/
theorem localExchangeRotationPositionCost_le
    (θ : (ι → Bool) → ι → ℝ) (dφ : ι × κ → ℝ) (ψ : (ι → Bool) → ℂ)
    (active : Finset ι) (M : ℝ)
    (hLocal : ∀ p : ι × κ, dφ p ^ 2 ≤ if p.1 ∈ active then M else 0) :
    localExchangeRotationPositionCost θ dφ ψ ≤
      (Fintype.card κ : ℝ) * M * ((active.card : ℝ) * ∑ s, ‖ψ s‖ ^ 2) := by
  have hMass (a : ι) : (∑ s, Real.cos (θ s a) ^ 2 * ‖ψ s‖ ^ 2) ≤ ∑ s, ‖ψ s‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro s _
    apply mul_le_of_le_one_left (sq_nonneg _)
    nlinarith only [Real.sin_sq_add_cos_sq (θ s a), sq_nonneg (Real.sin (θ s a))]
  have hNonneg : 0 ≤ ∑ s, ‖ψ s‖ ^ 2 := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  calc
    _ ≤ ∑ p : ι × κ, dφ p ^ 2 * ∑ s, ‖ψ s‖ ^ 2 :=
      Finset.sum_le_sum (fun p _ ↦ mul_le_mul_of_nonneg_left (hMass p.1) (sq_nonneg _))
    _ = (∑ p : ι × κ, dφ p ^ 2) * ∑ s, ‖ψ s‖ ^ 2 := by rw [Finset.sum_mul]
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (sum_localExchangeAngle_deriv_sq_le_card active dφ M hLocal) hNonneg

/-- The joint kinetic comparison after integrating the position density.
The screening cost charges only the collision count. The rotation cost
charges only the count of labels in its spatial support. -/
theorem integral_localExchangeScreenedPositionKinetic_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → (ι × κ) → ℝ)
    (φ : ι → (κ → ℝ) → ℝ) (θ : ((ι × κ) → ℝ) → (ι → Bool) → ι → ℝ)
    (ψ : ((ι × κ) → ℝ) → (ι → Bool) → ℂ)
    (dφ : Ω → ι × κ → ℝ) (dθ : Ω → (ι × κ) → (ι → Bool) → ι → ℝ)
    (dψ : Ω → (ι × κ) → (ι → Bool) → ℂ) (j : ℕ)
    (collisionCount : Ω → (ι → Bool) → ℝ) (active : Ω → Finset ι) (Mscreen Mrot : ℝ)
    (hFixed : ∀ y s, localExchangePhysicalCount s ≠ j → ψ y s = 0)
    (hφ : ∀ᵐ ω ∂μ, ∀ p : ι × κ, HasDerivAt
      (fun y ↦ φ p.1 (fun k ↦ Function.update (X ω) p y (p.1, k))) (dφ ω p) (X ω p))
    (hθ : ∀ᵐ ω ∂μ, ∀ p s a,
      HasDerivAt (fun y ↦ θ (Function.update (X ω) p y) s a) (dθ ω p s a) (X ω p))
    (hψ : ∀ᵐ ω ∂μ, ∀ p s, HasDerivAt (fun y ↦ ψ (Function.update (X ω) p y) s) (dψ ω p s) (X ω p))
    (hScreen : ∀ᵐ ω ∂μ, ∀ s,
      (∑ p : ι × κ, ∑ a, dθ ω p s a ^ 2) ≤ Mscreen * collisionCount ω s)
    (hLocal : ∀ᵐ ω ∂μ, ∀ p : ι × κ, dφ ω p ^ 2 ≤ if p.1 ∈ active ω then Mrot else 0)
    (hInput : Integrable (fun ω ↦ ∑ p : ι × κ, ∑ s, ‖dψ ω p s‖ ^ 2) μ)
    (hCollision : Integrable (fun ω ↦ ∑ s, collisionCount ω s * ‖ψ (X ω) s‖ ^ 2) μ)
    (hCount : Integrable (fun ω ↦ ((active ω).card : ℝ) * ∑ s, ‖ψ (X ω) s‖ ^ 2) μ)
    (hMeas : AEStronglyMeasurable (fun ω ↦ localExchangeScreenedPositionKinetic φ θ ψ (X ω)) μ) :
    (∫ ω, localExchangeScreenedPositionKinetic φ θ ψ (X ω) ∂μ) ≤
      (∫ ω, ∑ p : ι × κ, ∑ s, ‖dψ ω p s‖ ^ 2 ∂μ) +
        Mscreen * (∫ ω, ∑ s, collisionCount ω s * ‖ψ (X ω) s‖ ^ 2 ∂μ) +
        (Fintype.card κ : ℝ) * Mrot * (∫ ω, ((active ω).card : ℝ) * ∑ s, ‖ψ (X ω) s‖ ^ 2 ∂μ) := by
  let E (ω : Ω) : ℝ := ∑ p : ι × κ, ∑ s, ‖dψ ω p s‖ ^ 2
  let collisions (ω : Ω) : ℝ := ∑ s, collisionCount ω s * ‖ψ (X ω) s‖ ^ 2
  let count (ω : Ω) : ℝ := (active ω).card * ∑ s, ‖ψ (X ω) s‖ ^ 2
  let C := (Fintype.card κ : ℝ) * Mrot
  have hComparison : ∀ᵐ ω ∂μ, localExchangeScreenedPositionKinetic φ θ ψ (X ω) ≤
      E ω + Mscreen * collisions ω + C * count ω := by
    filter_upwards [hφ, hθ, hψ, hScreen, hLocal] with ω hφω hθω hψω hScreenω hLocalω
    rw [localExchangeScreenedPositionKinetic_eq φ θ ψ (X ω) (dφ ω) (dθ ω) (dψ ω) j
      hφω hθω hψω hFixed]
    exact add_le_add (add_le_add (le_refl (E ω))
      (localExchangeScreeningPositionCost_le (dθ ω) (ψ (X ω)) (collisionCount ω) Mscreen hScreenω))
      (localExchangeRotationPositionCost_le (θ (X ω)) (dφ ω) (ψ (X ω)) (active ω) Mrot hLocalω)
  have hInput' : Integrable E μ := hInput
  have hCollision' : Integrable collisions μ := hCollision
  have hCount' : Integrable count μ := hCount
  have hFirst : Integrable (fun ω ↦ E ω + Mscreen * collisions ω) μ :=
    hInput'.add (hCollision'.const_mul Mscreen)
  have hBound : Integrable (fun ω ↦ E ω + Mscreen * collisions ω + C * count ω) μ :=
    hFirst.add (hCount'.const_mul C)
  have hOut : Integrable (fun ω ↦ localExchangeScreenedPositionKinetic φ θ ψ (X ω)) μ :=
    hBound.mono' hMeas <| hComparison.mono fun ω h ↦ by
      have hNonneg : 0 ≤ localExchangeScreenedPositionKinetic φ θ ψ (X ω) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      simpa only [Real.norm_of_nonneg hNonneg] using h
  calc
    _ ≤ ∫ ω, (E ω + Mscreen * collisions ω + C * count ω) ∂μ := integral_mono_ae hOut hBound hComparison
    _ = _ := by
      rw [integral_add hFirst (hCount'.const_mul C),
        integral_add hInput' (hCollision'.const_mul Mscreen), integral_const_mul, integral_const_mul]

end
end BoseEinstein
