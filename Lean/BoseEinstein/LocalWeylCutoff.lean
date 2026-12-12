import BoseEinstein.LocalWeylCore
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Weyl cutoff continuity on the generator domain

The displacement orbit has constant derivative norm once its derivative at
zero exists. Orthogonality of the retained and discarded tests then gives
the cutoff estimate for each vector in the generator domain.
-/

namespace BoseEinstein

open Filter
open scoped InnerProductSpace Topology

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

variable (exponential : E → H)
  (gram : ∀ x y, ⟪exponential x, exponential y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ)
  (dense : Dense (Submodule.span ℂ (Set.range exponential) : Set H))

/-- A vector in the domain of the infinitesimal Weyl generator has its
derivative transported by the one-parameter group at every real time. -/
theorem hasDerivAt_weylDisplacement_orbit (g : E) (v d : H)
    (h : HasDerivAt (fun s : ℝ ↦
      weylDisplacement exponential gram dense ((s : ℂ) • g) v) d 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ weylDisplacement exponential gram dense ((s : ℂ) • g) v)
      (weylDisplacement exponential gram dense ((t : ℂ) • g) d) t := by
  let U (s : ℝ) := weylDisplacement exponential gram dense ((s : ℂ) • g)
  change HasDerivAt (fun s ↦ U s v) (U t d) t
  have h₀ : HasDerivAt (fun s ↦ U s v) d (t - t) := by simpa only [sub_self] using h
  have hshift : HasDerivAt (fun s ↦ U (s - t) v) d t := by
    have ht : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
    simpa only [one_smul, Function.comp_def] using h₀.scomp (h := fun s : ℝ ↦ s - t) t ht
  let A : H →L[ℝ] H := (U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hcomp : A ∘ (fun s ↦ U (s - t) v) = fun s ↦ U s v := by
    funext s
    change U t (U (s - t) v) = U s v
    simpa only [show t + (s - t) = s by ring, U] using
      weylDisplacement_real_smul_add exponential gram dense g t (s - t) v
  have hA := A.hasFDerivAt.comp_hasDerivAt t hshift
  rw [hcomp] at hA
  exact hA

/-- The increment of a Weyl orbit over the unit interval is bounded by the
norm of its derivative at zero. -/
theorem norm_weylDisplacement_sub_le (g : E) (v d : H)
    (h : HasDerivAt (fun s : ℝ ↦
      weylDisplacement exponential gram dense ((s : ℂ) • g) v) d 0) :
    ‖weylDisplacement exponential gram dense g v - v‖ ≤ ‖d‖ := by
  have hbound := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ ↦ (hasDerivAt_weylDisplacement_orbit exponential gram dense g v d h t).hasDerivWithinAt)
    (fun t _ ↦ ((weylDisplacement exponential gram dense ((t : ℂ) • g)).norm_map d).le)
  simpa only [Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul,
    weylDisplacement_zero] using hbound

/-- The matrix-coefficient displacement error for an orthogonal test tail.
For a unit vector the bound is the infinitesimal generator norm. -/
theorem norm_inner_weylDisplacement_cutoff_sub_le (f g : E) (u v d : H)
    (hfg : ⟪f, g⟫_ℂ = 0)
    (h : HasDerivAt (fun s : ℝ ↦
      weylDisplacement exponential gram dense ((s : ℂ) • g) v) d 0) :
    ‖⟪u, weylDisplacement exponential gram dense (f + g) v⟫_ℂ -
      ⟪u, weylDisplacement exponential gram dense f v⟫_ℂ‖ ≤ ‖u‖ * ‖d‖ := by
  rw [← inner_sub_right,
    weylDisplacement_add_of_inner_eq_zero exponential gram dense f g hfg v, ← map_sub]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(weylDisplacement exponential gram dense f).norm_map]
  exact mul_le_mul_of_nonneg_left
    (norm_weylDisplacement_sub_le exponential gram dense g v d h) (norm_nonneg _)

/-- On the generator domain, annihilation and creation norms give the
square-root bound used for the tail of the Weyl characteristic function. -/
theorem norm_inner_weylDisplacement_cutoff_le_sqrt (f g : E) (v a aStar : H)
    (hfg : ⟪f, g⟫_ℂ = 0) (hv : ‖v‖ = 1) (m : ℝ)
    (ha : ‖a‖ ^ 2 ≤ m) (haStar : ‖aStar‖ ^ 2 ≤ m + ‖g‖ ^ 2)
    (h : HasDerivAt (fun s : ℝ ↦
      weylDisplacement exponential gram dense ((s : ℂ) • g) v) (aStar - a) 0) :
    ‖⟪v, weylDisplacement exponential gram dense (f + g) v⟫_ℂ -
      ⟪v, weylDisplacement exponential gram dense f v⟫_ℂ‖ ≤
      Real.sqrt m + Real.sqrt (m + ‖g‖ ^ 2) := by
  have ha' : ‖a‖ ≤ Real.sqrt m := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt ha
  have haStar' : ‖aStar‖ ≤ Real.sqrt (m + ‖g‖ ^ 2) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt haStar
  calc
    _ ≤ ‖v‖ * ‖aStar - a‖ :=
      norm_inner_weylDisplacement_cutoff_sub_le exponential gram dense f g v v _ hfg h
    _ ≤ ‖aStar‖ + ‖a‖ := by rw [hv, one_mul]; exact norm_sub_le _ _
    _ ≤ _ := by rw [add_comm (Real.sqrt _)]; exact add_le_add haStar' ha'

/-- A diagonal occupation bound controls the annihilation moment of a
Fourier tail by the squared supremum of its Fourier amplitudes. -/
theorem fourier_tail_occupation_le {ι : Type*} {occupation : ι → ℝ} {a : ι → ℂ}
    (hoccupation : ∀ i, 0 ≤ occupation i) (hs : Summable occupation) {A V : ℝ}
    (hA : ∀ i, ‖a i‖ ≤ A) (hV : 0 ≤ V) :
    (∑' i, ‖a i‖ ^ 2 * occupation i) / V ≤ A ^ 2 * ((∑' i, occupation i) / V) := by
  have hTerm (i : ι) : ‖a i‖ ^ 2 * occupation i ≤ A ^ 2 * occupation i :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hA i) 2) (hoccupation i)
  have hMajor := hs.mul_left (A ^ 2)
  have hSummable := hMajor.of_nonneg_of_le (fun i ↦ mul_nonneg (sq_nonneg _) (hoccupation i)) hTerm
  calc
    _ ≤ (∑' i, A ^ 2 * occupation i) / V :=
      div_le_div_of_nonneg_right (hSummable.tsum_le_tsum hTerm hMajor) hV
    _ = _ := by rw [tsum_mul_left, mul_div_assoc]

/-- The cutoff error vanishes if the Fourier tail tends to zero in supremum
and Hilbert norm, and the particle density stays bounded by `D`. -/
theorem tendsto_zero_weyl_cutoff_error {ι : Type*} {l : Filter ι}
    {δ r : ι → ℝ} {err : ι → ℂ} (D : ℝ)
    (hδ : Tendsto δ l (𝓝 0)) (hr : Tendsto r l (𝓝 0))
    (hbound : ∀ᶠ i in l, ‖err i‖ ≤
      Real.sqrt (D * δ i ^ 2) + Real.sqrt (D * δ i ^ 2 + r i ^ 2)) :
    Tendsto err l (𝓝 0) := by
  have h₁ : Tendsto (fun i ↦ D * δ i ^ 2) l (𝓝 0) := by
    simpa using tendsto_const_nhds (x := D) |>.mul (hδ.pow 2)
  have h₂ : Tendsto (fun i ↦ D * δ i ^ 2 + r i ^ 2) l (𝓝 0) := by
    simpa using h₁.add (hr.pow 2)
  have h₃ : Tendsto (fun i ↦ Real.sqrt (D * δ i ^ 2)) l (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h₁
  have h₄ : Tendsto (fun i ↦ Real.sqrt (D * δ i ^ 2 + r i ^ 2)) l (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h₂
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall (fun i ↦ norm_nonneg (err i))) hbound
    (by simpa using h₃.add h₄)

end

end BoseEinstein
