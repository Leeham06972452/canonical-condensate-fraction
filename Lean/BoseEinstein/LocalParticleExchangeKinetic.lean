import BoseEinstein.LocalParticleExchange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Kinetic cost of a species rotation

At a fixed spatial configuration, differentiation in one particle
coordinate acts on the angle at that label. The derivative of the
rotation adds the amplitude with that one label's species reversed, with
a sign. This amplitude has no cross term with the input derivative when
the input has fixed physical particle number.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- Reverse the species at a single label. -/
def localExchangeFlip (i : ι) : Equiv.Perm (ι → Bool) where
  toFun s := Function.update s i (!(s i))
  invFun s := Function.update s i (!(s i))
  left_inv s := by
    funext k
    by_cases h : k = i
    · subst k
      simp
    · simp [Function.update_of_ne h]
  right_inv s := by
    funext k
    by_cases h : k = i
    · subst k
      simp
    · simp [Function.update_of_ne h]

@[simp] theorem localExchangeFlip_apply_self (i : ι) (s : ι → Bool) :
    localExchangeFlip i s i = !(s i) := by
  simp [localExchangeFlip]

theorem localExchangeFlip_apply_of_ne (i : ι) (s : ι → Bool) {k : ι} (hk : k ≠ i) :
    localExchangeFlip i s k = s k := by
  simp [localExchangeFlip, Function.update_of_ne hk]

@[simp] theorem localExchangeFlip_apply_flip (i : ι) (s : ι → Bool) :
    localExchangeFlip i (localExchangeFlip i s) = s :=
  (localExchangeFlip i).left_inv s

variable [Fintype ι]

/-- The number of labels in the physical species in an assignment. -/
def localExchangePhysicalCount (s : ι → Bool) : ℕ :=
  ∑ k, if s k then 0 else 1

theorem localExchangePhysicalCount_flip_ne (i : ι) (s : ι → Bool) :
    localExchangePhysicalCount (localExchangeFlip i s) ≠ localExchangePhysicalCount s := by
  have hRest : (∑ k ∈ Finset.univ.erase i, if localExchangeFlip i s k then (0 : ℕ) else 1) =
      ∑ k ∈ Finset.univ.erase i, if s k then (0 : ℕ) else 1 := by
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    rw [localExchangeFlip_apply_of_ne i s (Finset.ne_of_mem_erase hk)]
  unfold localExchangePhysicalCount
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    hRest, localExchangeFlip_apply_self]
  cases s i <;> simp

/-- The sign of the infinitesimal rotation acting on one species. -/
def localExchangeGeneratorSign (s : Bool) : ℝ :=
  if s then -1 else 1

/-- Infinitesimal species rotation at one label, before applying the
ordinary rotation to all labels. -/
def localExchangeGenerator (i : ι) (ψ : (ι → Bool) → ℂ) (s : ι → Bool) : ℂ :=
  (localExchangeGeneratorSign (s i) : ℂ) * ψ (localExchangeFlip i s)

omit [Fintype ι] in
private theorem norm_localExchangeGenerator (i : ι) (ψ : (ι → Bool) → ℂ) (s : ι → Bool) :
    ‖localExchangeGenerator i ψ s‖ = ‖ψ (localExchangeFlip i s)‖ := by
  unfold localExchangeGenerator localExchangeGeneratorSign
  cases s i <;> simp

/-- At fixed physical particle number, the infinitesimal rotation and
the input derivative are supported on disjoint species assignments. The
kinetic correction is exactly the angle derivative squared times the
input squared norm. -/
theorem sum_localExchange_kinetic_fixedNumber
    (θ : ι → ℝ) (i : ι) (ψ ψ' : (ι → Bool) → ℂ) (d : ℝ) (j : ℕ)
    (hψ : ∀ s, localExchangePhysicalCount s ≠ j → ψ s = 0)
    (hψ' : ∀ s, localExchangePhysicalCount s ≠ j → ψ' s = 0) :
    (∑ r, ‖localExchangeAmplitude θ (fun s ↦ ψ' s + (d : ℂ) * localExchangeGenerator i ψ s) r‖ ^ 2) =
      (∑ s, ‖ψ' s‖ ^ 2) + d ^ 2 * ∑ s, ‖ψ s‖ ^ 2 := by
  let η (s : ι → Bool) := ψ' s + (d : ℂ) * localExchangeGenerator i ψ s
  have hSplit (s : ι → Bool) :
      ‖η s‖ ^ 2 = ‖ψ' s‖ ^ 2 + d ^ 2 * ‖ψ (localExchangeFlip i s)‖ ^ 2 := by
    by_cases h : localExchangePhysicalCount s = j
    · have hFlip : localExchangePhysicalCount (localExchangeFlip i s) ≠ j :=
        h ▸ localExchangePhysicalCount_flip_ne i s
      simp [η, localExchangeGenerator, hψ _ hFlip]
    · simp [η, hψ' _ h, norm_localExchangeGenerator, mul_pow, Real.norm_eq_abs, sq_abs]
  calc
    _ = ∑ s, ‖η s‖ ^ 2 := by
      simpa only [one_mul] using
        sum_localExchangeAmplitude_weighted_norm_sq θ η (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    _ = (∑ s, ‖ψ' s‖ ^ 2) + d ^ 2 * ∑ s, ‖ψ (localExchangeFlip i s)‖ ^ 2 := by
      simp_rw [hSplit, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [Equiv.sum_comp (localExchangeFlip i) (fun s ↦ ‖ψ s‖ ^ 2)]

private theorem hasDerivAt_localExchangeCoefficient {g : ℝ → ℝ} {d x : ℝ}
    (hg : HasDerivAt g d x) (r s : Bool) :
    HasDerivAt (fun y ↦ localExchangeCoefficient (g y) r s)
      (d * localExchangeGeneratorSign (!s) * localExchangeCoefficient (g x) r (!s)) x := by
  have hCos := (Real.hasDerivAt_cos (g x)).comp x hg
  have hSin := (Real.hasDerivAt_sin (g x)).comp x hg
  have hNeg : HasDerivAt (fun y ↦ -Real.sin (g y)) (-(Real.cos (g x) * d)) x := hSin.neg
  cases r <;> cases s
  · simpa [Function.comp_def, localExchangeCoefficient, localExchangeGeneratorSign, mul_comm] using hCos
  · simpa [Function.comp_def, localExchangeCoefficient, localExchangeGeneratorSign, mul_comm] using hSin
  · simpa [localExchangeCoefficient, localExchangeGeneratorSign, mul_comm] using hNeg
  · simpa [Function.comp_def, localExchangeCoefficient, localExchangeGeneratorSign, mul_comm] using hCos

private theorem hasDerivAt_localExchangeTensor (θ : ι → ℝ) (i : ι)
    {g : ℝ → ℝ} {d x : ℝ} (hg : HasDerivAt g d x) (r s : ι → Bool) :
    HasDerivAt (fun y ↦ localExchangeTensor (Function.update θ i (g y)) r s)
      ((d : ℂ) * (localExchangeGeneratorSign (localExchangeFlip i s i) : ℂ) *
        localExchangeTensor (Function.update θ i (g x)) r (localExchangeFlip i s)) x := by
  let other (t : ι → Bool) := ∏ k ∈ Finset.univ.erase i,
    (localExchangeCoefficient (θ k) (r k) (t k) : ℂ)
  have hTensor (y : ℝ) (t : ι → Bool) :
      localExchangeTensor (Function.update θ i (g y)) r t =
        other t * (localExchangeCoefficient (g y) (r i) (t i) : ℂ) := by
    unfold localExchangeTensor
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hOther : other (localExchangeFlip i s) = other s := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [localExchangeFlip_apply_of_ne i s (Finset.ne_of_mem_erase hk)]
  have hCoeff := hasDerivAt_localExchangeCoefficient hg (r i) (s i)
  have hComplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hCoeff
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at hComplex
  rw [show (fun y ↦ localExchangeTensor (Function.update θ i (g y)) r s) =
    (fun y ↦ other s * (localExchangeCoefficient (g y) (r i) (s i) : ℂ)) from funext (hTensor · s)]
  convert hComplex.const_mul (other s) using 1
  rw [hTensor, hOther, localExchangeFlip_apply_self]
  simp only [Complex.ofReal_mul]
  ring

/-- If one angle changes along a spatial direction, differentiation of the
rotated amplitude is rotation of the input derivative plus the generator
at that label, multiplied by the angle derivative. -/
theorem hasDerivAt_localExchangeAmplitude (θ : ι → ℝ) (i : ι)
    {g : ℝ → ℝ} {d x : ℝ} (hg : HasDerivAt g d x)
    (ψ : ℝ → (ι → Bool) → ℂ) (ψ' : (ι → Bool) → ℂ)
    (hψ : ∀ s, HasDerivAt (fun y ↦ ψ y s) (ψ' s) x) (r : ι → Bool) :
    HasDerivAt (fun y ↦ localExchangeAmplitude (Function.update θ i (g y)) (ψ y) r)
      (localExchangeAmplitude (Function.update θ i (g x))
        (fun s ↦ ψ' s + (d : ℂ) * localExchangeGenerator i (ψ x) s) r) x := by
  let θ₀ := Function.update θ i (g x)
  let A (s : ι → Bool) := localExchangeTensor θ₀ r s
  let C (s : ι → Bool) := (d : ℂ) * (localExchangeGeneratorSign (localExchangeFlip i s i) : ℂ) *
    A (localExchangeFlip i s)
  have hTerm (s : ι → Bool) :
      HasDerivAt (fun y ↦ localExchangeTensor (Function.update θ i (g y)) r s * ψ y s)
        (C s * ψ x s + A s * ψ' s) x :=
    (hasDerivAt_localExchangeTensor θ i hg r s).mul (hψ s)
  have hSum : HasDerivAt (fun y ↦ localExchangeAmplitude (Function.update θ i (g y)) (ψ y) r)
      (∑ s, (C s * ψ x s + A s * ψ' s)) x := by
    simpa only [localExchangeAmplitude] using HasDerivAt.fun_sum (u := Finset.univ) (fun s _ ↦ hTerm s)
  let B (s : ι → Bool) := A s * ((d : ℂ) * localExchangeGenerator i (ψ x) s)
  have hReindex : (∑ s, C s * ψ x s) = ∑ s, B s := by
    calc
      _ = ∑ s, B (localExchangeFlip i s) := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [C, B, localExchangeGenerator, localExchangeFlip_apply_flip]
        ring
      _ = _ := Equiv.sum_comp (localExchangeFlip i) B
  rw [Finset.sum_add_distrib, hReindex, add_comm] at hSum
  simpa only [localExchangeAmplitude, mul_add, Finset.sum_add_distrib, A, B, θ₀] using hSum

/-- Differentiating the rotated wave in a coordinate incurs precisely the
rotation gradient cost for a wave of fixed physical particle number. -/
theorem sum_deriv_localExchangeAmplitude_norm_sq_fixedNumber
    (θ : ι → ℝ) (i : ι) {g : ℝ → ℝ} {d x : ℝ} (hg : HasDerivAt g d x)
    (ψ : ℝ → (ι → Bool) → ℂ) (ψ' : (ι → Bool) → ℂ) (j : ℕ)
    (hψ : ∀ s, HasDerivAt (fun y ↦ ψ y s) (ψ' s) x)
    (hFixed : ∀ y s, localExchangePhysicalCount s ≠ j → ψ y s = 0) :
    (∑ r, ‖deriv (fun y ↦ localExchangeAmplitude (Function.update θ i (g y)) (ψ y) r) x‖ ^ 2) =
      (∑ s, ‖ψ' s‖ ^ 2) + d ^ 2 * ∑ s, ‖ψ x s‖ ^ 2 := by
  have hFixedDeriv (s : ι → Bool) (hs : localExchangePhysicalCount s ≠ j) : ψ' s = 0 := by
    have h0 := hψ s
    rw [show (fun y ↦ ψ y s) = fun _ ↦ (0 : ℂ) from funext (fun y ↦ hFixed y s hs)] at h0
    exact h0.unique (hasDerivAt_const x 0)
  simp_rw [(hasDerivAt_localExchangeAmplitude θ i hg ψ ψ' hψ _).deriv]
  exact sum_localExchange_kinetic_fixedNumber _ i (ψ x) ψ' d j (hFixed x) hFixedDeriv

end
end BoseEinstein
