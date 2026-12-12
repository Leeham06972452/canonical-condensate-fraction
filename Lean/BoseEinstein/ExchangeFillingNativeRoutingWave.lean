import BoseEinstein.ExchangeFillingRoutingVolume

/-! The configuration-dependent routing as a scalar wave on tagged positions. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

open private measurable_screeningAmplitude screeningAmplitude_sq_le_one
  from BoseEinstein.ExchangeFillingScreeningIsometryWave

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι] [DecidableEq ι]

local notation "Position" => X ⊕ Y
local notation "Routed" => (X ⊕ Y) ⊕ Y

/-- Evaluate the screened wave using the branch indicated by its output
tags and the input positions recovered by forgetting those tags. -/
def exchangeFillingNativeRoutingValue (θ : ι → (ι → Position) → ℝ)
    (U : (ι → Position) → ℂ) (z : ι → Routed) : ℂ :=
  let x := fun i ↦ exchangeFillingForgetRoute (z i)
  let d := fun i ↦ exchangeFillingReadRoute (z i)
  (exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) d : ℂ) * U x

variable (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

local notation "inputVolume" => Measure.pi fun _ : ι ↦ exchangeFillingWithSpectatorMeasure μ ν
local notation "outputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (exchangeFillingWithSpectatorMeasure μ ν) ν

variable (θ : ι → (ι → X ⊕ Y) → ℝ) (hθ : ∀ a, Measurable (θ a))

include hθ in
omit [DecidableEq ι] in
private theorem measurable_exchangeFillingNativeRoutingValue
    {U : (ι → Position) → ℂ} (hU : Measurable U) :
    Measurable (exchangeFillingNativeRoutingValue θ U) := by
  let f := fun z : ι → Routed ↦ fun i ↦ exchangeFillingForgetRoute (z i)
  have hf : Measurable f := Measurable.of_eval
    fun i ↦ measurable_exchangeFillingForgetRoute.comp (measurable_pi_apply i)
  refine (Complex.measurable_ofReal.comp ?_).mul (hU.comp hf)
  unfold exchangeScreenAssignmentAmplitude
  apply Finset.measurable_prod
  intro a _
  have hRead : Measurable (fun z : ι → Routed ↦ exchangeFillingReadRoute (z a)) :=
    measurable_exchangeFillingReadRoute.comp (measurable_pi_apply a)
  exact Measurable.ite (hRead (measurableSet_singleton true))
    (Real.continuous_sin.measurable.comp ((hθ a).comp hf))
    (Real.continuous_cos.measurable.comp ((hθ a).comp hf))

omit [MeasurableSpace X] [MeasurableSpace Y] [DecidableEq ι] in
private theorem exchangeFillingNativeRoutingValue_tag (d : ι → Bool)
    (U : (ι → Position) → ℂ) {x : ι → Position} (hx : x ∈ exchangeFillingValidRoute d) :
    exchangeFillingNativeRoutingValue θ U (fun i ↦ exchangeFillingTagRoute (d i) (x i)) =
      (exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) d : ℂ) * U x := by
  have hx' : (fun i ↦ exchangeFillingForgetRoute (exchangeFillingTagRoute (d i) (x i))) = x :=
    funext fun i ↦ exchangeFillingForgetRoute_tag (d i) (x i)
  dsimp only [exchangeFillingNativeRoutingValue]
  rw [hx', exchangeFillingReadRoute_tag_valid hx]

omit [MeasurableSpace X] [MeasurableSpace Y] [DecidableEq ι] in
private theorem exchangeFillingAmplitude_eq_zero_of_invalid
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (d : ι → Bool) {x : ι → Position} (hx : x ∉ exchangeFillingValidRoute d) :
    exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) d = 0 := by
  have hBad : ∃ i, x i ∉ (if d i then range Sum.inr else univ) := by
    by_contra! h
    exact hx (fun i _ ↦ h i)
  obtain ⟨i, hi⟩ := hBad
  have hd : d i = true := by
    cases h : d i
    · simp [h] at hi
    · rfl
  obtain ⟨p, hp⟩ : ∃ p, x i = Sum.inl p := by
    cases h : x i with
    | inl p => exact ⟨p, rfl⟩
    | inr p => exact False.elim (hi (by simp [hd, h]))
  unfold exchangeScreenAssignmentAmplitude
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hd, hPhysical x i p hp])

private abbrev exchangeFillingRouteBranch (d : ι → Bool) :
    (ι → Position) → (ι → Routed) := fun x i ↦ exchangeFillingTagRoute (d i) (x i)

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_exchangeFillingRouteBranch (d : ι → Bool) :
    Measurable (exchangeFillingRouteBranch d : (ι → Position) → (ι → Routed)) :=
  Measurable.of_eval fun i ↦ (measurable_exchangeFillingTagRoute (d i)).comp (measurable_pi_apply i)

private def exchangeFillingRouteWeight (d : ι → Bool) (x : ι → Position) : ℝ :=
  exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) d ^ 2

include hθ in
omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem integrable_exchangeFillingRouteWeight (u : Lp ℂ 2 inputVolume) (d : ι → Bool) :
    Integrable (fun x ↦ exchangeFillingRouteWeight θ d x * ‖u x‖ ^ 2) inputVolume :=
  integrable_weighted_norm_sq _ ((measurable_screeningAmplitude θ hθ d).pow_const 2)
    (fun _ ↦ sq_nonneg _) (fun x ↦ screeningAmplitude_sq_le_one (fun a ↦ θ a x) d) u

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] [DecidableEq ι] in
private theorem exchangeFillingNativeRouting_sq_eq_branch_ae
    (u : Lp ℂ 2 inputVolume) (d : ι → Bool) :
    (fun x ↦ ‖exchangeFillingNativeRoutingValue θ u (exchangeFillingRouteBranch d x)‖ ^ 2)
      =ᵐ[(inputVolume).restrict (exchangeFillingValidRoute d)]
        (fun x ↦ exchangeFillingRouteWeight θ d x * ‖u x‖ ^ 2) := by
  filter_upwards [ae_restrict_mem (μ := inputVolume) (measurableSet_exchangeFillingValidRoute d)] with x hx
  rw [exchangeFillingNativeRoutingValue_tag θ d u hx]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, exchangeFillingRouteWeight]

include hθ in
private theorem integrable_exchangeFillingNativeRoutingValue_sq (u : Lp ℂ 2 inputVolume) :
    Integrable (fun z ↦ ‖exchangeFillingNativeRoutingValue θ u z‖ ^ 2) outputVolume := by
  have hMeas := ((measurable_exchangeFillingNativeRoutingValue θ hθ (Lp.stronglyMeasurable u).measurable).norm).pow_const 2
  rw [exchangeFillingRoutedVolume_pi μ ν]
  apply integrable_finsetSum_measure.2
  intro d _
  rw [integrable_map_measure hMeas.aestronglyMeasurable (measurable_exchangeFillingRouteBranch d).aemeasurable]
  exact ((integrable_exchangeFillingRouteWeight μ ν θ hθ u d).mono_measure Measure.restrict_le_self).congr
    (exchangeFillingNativeRouting_sq_eq_branch_ae μ ν θ u d).symm

include hθ in
private theorem memLp_exchangeFillingNativeRoutingValue (u : Lp ℂ 2 inputVolume) :
    MemLp (exchangeFillingNativeRoutingValue θ u) 2 outputVolume :=
  (memLp_two_iff_integrable_sq_norm
    (measurable_exchangeFillingNativeRoutingValue θ hθ (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable).2
    (integrable_exchangeFillingNativeRoutingValue_sq μ ν θ hθ u)

include hθ in
private theorem integral_exchangeFillingNativeRoutingValue_sq
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0) (u : Lp ℂ 2 inputVolume) :
    (∫ z, ‖exchangeFillingNativeRoutingValue θ u z‖ ^ 2 ∂outputVolume) =
      ∫ x, ‖u x‖ ^ 2 ∂inputVolume := by
  have hMeas := ((measurable_exchangeFillingNativeRoutingValue θ hθ (Lp.stronglyMeasurable u).measurable).norm).pow_const 2
  have hIntegrable (d : ι → Bool) : Integrable (fun z ↦ ‖exchangeFillingNativeRoutingValue θ u z‖ ^ 2)
      (((inputVolume).restrict (exchangeFillingValidRoute d)).map (exchangeFillingRouteBranch d)) := by
    rw [integrable_map_measure hMeas.aestronglyMeasurable (measurable_exchangeFillingRouteBranch d).aemeasurable]
    exact ((integrable_exchangeFillingRouteWeight μ ν θ hθ u d).mono_measure Measure.restrict_le_self).congr
      (exchangeFillingNativeRouting_sq_eq_branch_ae μ ν θ u d).symm
  rw [exchangeFillingRoutedVolume_pi μ ν, integral_finsetSum_measure (fun d _ ↦ hIntegrable d)]
  calc
    _ = ∑ d : ι → Bool, ∫ x, exchangeFillingRouteWeight θ d x * ‖u x‖ ^ 2 ∂inputVolume := by
      apply Finset.sum_congr rfl
      intro d _
      rw [integral_map (measurable_exchangeFillingRouteBranch d).aemeasurable hMeas.aestronglyMeasurable,
        integral_congr_ae (exchangeFillingNativeRouting_sq_eq_branch_ae μ ν θ u d)]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [exchangeFillingRouteWeight, exchangeFillingAmplitude_eq_zero_of_invalid θ hPhysical d hx]
    _ = _ := by
      rw [← integral_finsetSum _ (fun d _ ↦ integrable_exchangeFillingRouteWeight μ ν θ hθ u d)]
      simp only [exchangeFillingRouteWeight, ← Finset.sum_mul, sum_exchangeScreenAssignmentAmplitude_sq, one_mul]

set_option maxHeartbeats 950000 in
/-- Screening followed by adjoining the discarded tags is an isometry
of the actual position Hilbert spaces. Only auxiliary labels can be routed. -/
def exchangeFillingNativeRouting
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0) :
    Lp ℂ 2 inputVolume →ₗᵢ[ℂ] Lp ℂ 2 outputVolume where
  toLinearMap :=
    { toFun := fun u ↦ (memLp_exchangeFillingNativeRoutingValue μ ν θ hθ u).toLp _
      map_add' := by
        intro u v
        let h (w : Lp ℂ 2 inputVolume) := memLp_exchangeFillingNativeRoutingValue μ ν θ hθ w
        apply Lp.ext
        filter_upwards [(h (u + v)).coeFn_toLp, (h u).coeFn_toLp, (h v).coeFn_toLp,
          Lp.coeFn_add ((h u).toLp _) ((h v).toLp _),
          (exchangeFillingForgetRoute_quasiMeasurePreserving μ ν).ae (Lp.coeFn_add u v)]
          with x hAdd hu hv hLp hIn
        rw [hAdd, hLp]
        change _ = ((h u).toLp _) x + ((h v).toLp _) x
        rw [hu, hv]
        dsimp only [exchangeFillingNativeRoutingValue]
        rw [hIn]
        exact mul_add _ _ _
      map_smul' := by
        intro c u
        let h (w : Lp ℂ 2 inputVolume) := memLp_exchangeFillingNativeRoutingValue μ ν θ hθ w
        apply Lp.ext
        filter_upwards [(h (c • u)).coeFn_toLp, (h u).coeFn_toLp,
          Lp.coeFn_smul c ((h u).toLp _),
          (exchangeFillingForgetRoute_quasiMeasurePreserving μ ν).ae (Lp.coeFn_smul c u)]
          with x hSmul hu hLp hIn
        change ((h (c • u)).toLp _) x = (c • (h u).toLp _) x
        rw [hSmul, hLp]
        change _ = c • ((h u).toLp _) x
        rw [hu]
        dsimp only [exchangeFillingNativeRoutingValue]
        rw [hIn]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  norm_map' u := by
    change ‖(memLp_exchangeFillingNativeRoutingValue μ ν θ hθ u).toLp _‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [norm_toLp_complex_sq, integral_exchangeFillingNativeRoutingValue_sq μ ν θ hθ hPhysical]
    have h := norm_toLp_complex_sq (Lp.memLp u)
    rw [Lp.toLp_coeFn] at h
    exact h.symm

include hθ in
/-- The genuine native screening map has the routed pointwise formula. -/
theorem exchangeFillingNativeRouting_ae
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (u : Lp ℂ 2 inputVolume) (U : (ι → Position) → ℂ) (hU : u =ᵐ[inputVolume] U) :
    exchangeFillingNativeRouting μ ν θ hθ hPhysical u =ᵐ[outputVolume]
      exchangeFillingNativeRoutingValue θ U := by
  have h := (memLp_exchangeFillingNativeRoutingValue μ ν θ hθ u).coeFn_toLp
  filter_upwards [h, (exchangeFillingForgetRoute_quasiMeasurePreserving μ ν).ae hU] with x hx hu
  exact hx.trans (congrArg (fun v ↦ _ * v) hu)

end
end BoseEinstein
