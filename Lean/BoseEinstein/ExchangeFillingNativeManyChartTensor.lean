import BoseEinstein.ExchangeFillingNativeManyChartForm
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite independent tensors in the actual configuration Hilbert spaces. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology
noncomputable section

variable {S : Type*} [Fintype S] {X : S → Type*} [∀ s, MeasurableSpace (X s)]
variable (η : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (η s)]

private theorem memLp_exchangeFillingFiniteTensor (u : ∀ s, Lp ℂ 2 (η s)) :
    MemLp (fun x : ∀ s, X s ↦ ∏ s, u s (x s)) 2 (Measure.pi η) := by
  have hMeas : Measurable (fun x : ∀ s, X s ↦ ∏ s, u s (x s)) :=
    Finset.measurable_prod _ fun s _ ↦ (Lp.stronglyMeasurable (u s)).measurable.comp (measurable_pi_apply s)
  apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).2
  have hInt (s : S) : Integrable (fun x ↦ ‖u s x‖ ^ 2) (η s) :=
    (Lp.memLp (u s)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  simpa only [norm_prod, Finset.prod_pow] using Integrable.fintype_prod_dep hInt

/-- The actual tensor of an independent scalar wave from each indexed sector. -/
def exchangeFillingFiniteTensor (u : ∀ s, Lp ℂ 2 (η s)) : Lp ℂ 2 (Measure.pi η) :=
  (memLp_exchangeFillingFiniteTensor η u).toLp (fun x ↦ ∏ s, u s (x s))

theorem exchangeFillingFiniteTensor_ae (u : ∀ s, Lp ℂ 2 (η s)) :
    exchangeFillingFiniteTensor η u =ᵐ[Measure.pi η] fun x ↦ ∏ s, u s (x s) :=
  (memLp_exchangeFillingFiniteTensor η u).coeFn_toLp

theorem exchangeFillingFiniteTensor_ae_representatives (u : ∀ s, Lp ℂ 2 (η s)) (U : ∀ s, X s → ℂ)
    (hU : ∀ s, u s =ᵐ[η s] U s) :
    exchangeFillingFiniteTensor η u =ᵐ[Measure.pi η] fun x ↦ ∏ s, U s (x s) := by
  have hEval (s : S) := (Measure.quasiMeasurePreserving_eval η s).ae (hU s)
  filter_upwards [exchangeFillingFiniteTensor_ae η u, eventually_all.2 hEval] with x hx hRep
  rw [hx]
  exact Finset.prod_congr rfl fun s _ ↦ hRep s

/-- Inner products factor over all actual independent configuration tori. -/
theorem inner_exchangeFillingFiniteTensor (u v : ∀ s, Lp ℂ 2 (η s)) :
    ⟪exchangeFillingFiniteTensor η u, exchangeFillingFiniteTensor η v⟫_ℂ = ∏ s, ⟪u s, v s⟫_ℂ := by
  let g (s : S) (x : X s) := v s x * conj (u s x)
  calc
    _ = ∫ x : ∀ s, X s, ∏ s, g s (x s) ∂Measure.pi η := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [exchangeFillingFiniteTensor_ae η u, exchangeFillingFiniteTensor_ae η v] with x h₁ h₂
      rw [RCLike.inner_apply, h₁, h₂, map_prod, ← Finset.prod_mul_distrib]
    _ = ∏ s, ∫ x : X s, g s x ∂η s := integral_fintype_prod_eq_prod g
    _ = _ := by simp only [g, L2.inner_def, RCLike.inner_apply]

theorem norm_exchangeFillingFiniteTensor (u : ∀ s, Lp ℂ 2 (η s)) :
    ‖exchangeFillingFiniteTensor η u‖ = ∏ s, ‖u s‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _))).mp
  have h := inner_exchangeFillingFiniteTensor η u u
  simp only [inner_self_eq_norm_sq_to_K] at h
  change (Complex.ofReal ‖exchangeFillingFiniteTensor η u‖) ^ 2 = ∏ s, (Complex.ofReal ‖u s‖) ^ 2 at h
  simpa only [← Finset.prod_pow, ← Complex.ofReal_prod, ← Complex.ofReal_pow, Complex.ofReal_inj] using h

set_option maxHeartbeats 1100000 in
/-- The finite tensor depends continuously on the input Hilbert space factors. -/
theorem continuous_exchangeFillingFiniteTensor : Continuous (exchangeFillingFiniteTensor η) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let T := exchangeFillingFiniteTensor η
  change Tendsto T (𝓝 u) (𝓝 (T u))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hSq (v : ∀ s, Lp ℂ 2 (η s)) : ‖T v - T u‖ ^ 2 =
      (∏ s, ‖v s‖) ^ 2 - 2 * (∏ s, ⟪v s, u s⟫_ℂ).re + (∏ s, ‖u s‖) ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp only [T, inner_exchangeFillingFiniteTensor, norm_exchangeFillingFiniteTensor]
    rfl
  have hp : Continuous (fun v : ∀ s, Lp ℂ 2 (η s) ↦ ∏ s, ‖v s‖) :=
    continuous_finsetProd _ fun s _ ↦ (continuous_apply s).norm
  have hI : Continuous (fun v : ∀ s, Lp ℂ 2 (η s) ↦ ∏ s, ⟪v s, u s⟫_ℂ) :=
    continuous_finsetProd _ fun s _ ↦ (continuous_apply s).inner continuous_const
  have hCont : Continuous (fun v : ∀ s, Lp ℂ 2 (η s) ↦ ‖T v - T u‖ ^ 2) := by
    simp_rw [hSq]
    exact ((hp.pow 2).sub (continuous_const.mul (Complex.continuous_re.comp hI))).add continuous_const
  have hRoot : Continuous (fun v : ∀ s, Lp ℂ 2 (η s) ↦ ‖T v - T u‖) := by
    have h := Real.continuous_sqrt.comp hCont
    change Continuous (fun v ↦ Real.sqrt (‖T v - T u‖ ^ 2)) at h
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using h
  have h := (hRoot.continuousAt (x := u)).tendsto
  change Tendsto (fun v ↦ ‖T v - T u‖) (𝓝 u) (𝓝 ‖T u - T u‖) at h
  rwa [sub_self, norm_zero] at h

end
end BoseEinstein
