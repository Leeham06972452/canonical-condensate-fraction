import BoseEinstein.ScatteringTrialPeriodicProfile
import BoseEinstein.ScatteringTrialCutoffProfiles

/-!
# Lifted gradients of the physical cutoff factors

Before reaching the boundary of the centered cube, the torus radius
has the ordinary Euclidean differential. Beyond the cutoff the factor
is locally constant, including at a boundary of the centered cube.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- The pair gradient norm in lifted coordinates centered at the
specified periodic displacement. -/
def scatteringTrialPeriodicGradient (L : SideLength) (f : ℝ → ℝ) (x : Torus L) : ℝ :=
  ‖fderiv ℝ (fun y : Position ↦ scatteringTrialPeriodicPair L f (torusProjectLocalPosition L x y)) 0‖

private theorem torusProjectLocalPosition_centered_add (L : SideLength) (x : Torus L) (y : Position) :
    torusProjectLocalPosition L x y = torusProjectLocalPosition L 0 (centeredPosition L x + y) := by
  funext j
  change (y j : AddCircle L.val) + x j = ((centeredPosition L x j + y j : ℝ) : AddCircle L.val) + 0
  have hc : (centeredPosition L x j : AddCircle L.val) = x j := centralCoordinate_projects L (x j)
  rw [AddCircle.coe_add, hc, add_zero, add_comm]

private theorem eventuallyEq_torusDistance_projectLocalPosition (L : SideLength) (x : Torus L)
    (hx : torusDistance L x 0 < L.val / 2) :
    (fun y : Position ↦ torusDistance L (torusProjectLocalPosition L x y) 0) =ᶠ[𝓝 0]
      (fun y ↦ ‖centeredPosition L x + y‖) := by
  have hC : Continuous (fun y : Position ↦ ‖centeredPosition L x + y‖) :=
    (continuous_const.add continuous_id).norm
  have h : ‖centeredPosition L x + (0 : Position)‖ < L.val / 2 := by
    rwa [add_zero, ← torusDistance_zero_eq_norm_centeredPosition]
  filter_upwards [hC.continuousAt.eventually_mem (Iio_mem_nhds h)] with y hy
  change ‖centeredPosition L x + y‖ < L.val / 2 at hy
  rw [torusProjectLocalPosition_centered_add, torusDistance_projectLocalPosition_center_eq L 0 _ hy.le]

theorem scatteringTrialPeriodicGradient_eq_abs_deriv (L : SideLength) {f : ℝ → ℝ} (x : Torus L)
    (hx₀ : 0 < torusDistance L x 0) (hx : torusDistance L x 0 < L.val / 2)
    (hf : DifferentiableAt ℝ f (torusDistance L x 0)) :
    scatteringTrialPeriodicGradient L f x = |deriv f (torusDistance L x 0)| := by
  let p := centeredPosition L x
  have hp : torusDistance L x 0 = ‖p‖ := torusDistance_zero_eq_norm_centeredPosition L x
  have hp₀ : p ≠ 0 := norm_pos_iff.mp (hp ▸ hx₀)
  have hNorm : DifferentiableAt ℝ (fun y : Position ↦ ‖y‖) p := differentiableAt_id.norm ℝ hp₀
  have hRadius : HasFDerivAt (fun y : Position ↦ ‖p + y‖) (fderiv ℝ (fun y : Position ↦ ‖y‖) p) 0 := by
    have hAdd : HasFDerivAt (fun y : Position ↦ p + y) (ContinuousLinearMap.id ℝ Position) 0 :=
      (hasFDerivAt_id (0 : Position)).const_add p
    have hNorm' : HasFDerivAt (fun y : Position ↦ ‖y‖) (fderiv ℝ (fun y : Position ↦ ‖y‖) p) (p + 0) :=
      by simpa only [add_zero] using hNorm.hasFDerivAt
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using hNorm'.comp 0 hAdd
  have hFn : (fun y : Position ↦ scatteringTrialPeriodicPair L f (torusProjectLocalPosition L x y)) =ᶠ[𝓝 0]
      fun y ↦ f ‖p + y‖ := (eventuallyEq_torusDistance_projectLocalPosition L x hx).mono
    (fun _ h ↦ congrArg f h)
  have hf' : HasDerivAt f (deriv f (torusDistance L x 0)) ‖p + 0‖ := by
    simpa only [add_zero, ← hp] using hf.hasDerivAt
  rw [scatteringTrialPeriodicGradient, hFn.fderiv_eq]
  change ‖fderiv ℝ (f ∘ fun y ↦ ‖p + y‖) 0‖ = _
  rw [(hf'.comp_hasFDerivAt 0 hRadius).fderiv,
    norm_smul, norm_fderiv_norm hNorm, mul_one, Real.norm_eq_abs]

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_torusDistance_projectLocalPosition (L : SideLength) (x : Torus L) :
    Continuous (fun y : Position ↦ torusDistance L (torusProjectLocalPosition L x y) 0) := by
  have h1 : Continuous (torusProjectLocalPosition L x) := continuous_pi fun j ↦
    ((AddCircle.continuous_mk' L.val).comp (PiLp.continuous_apply 2 _ j)).add continuous_const
  let P (y : Position) : Torus L × Torus L := (torusProjectLocalPosition L x y, 0)
  let d (z : Torus L × Torus L) := torusDistance L z.1 z.2
  change Continuous (d ∘ P)
  exact (continuous_torusDistance L : Continuous d).comp (h1.prodMk continuous_const : Continuous P)

private theorem scatteringTrialPeriodicGradient_eq_zero_of_outer_lt (L : SideLength) (x : Torus L)
    {f : ℝ → ℝ} {R c : ℝ} (hSupp : ∀ r, R < r → f r = c) (hx : R < torusDistance L x 0) :
    scatteringTrialPeriodicGradient L f x = 0 := by
  have hZero : torusProjectLocalPosition L x (0 : Position) = x := by
    funext j
    change ((0 : ℝ) : AddCircle L.val) + x j = x j
    rw [AddCircle.coe_zero, zero_add]
  have hC := continuous_torusDistance_projectLocalPosition L x
  have hMem : torusDistance L (torusProjectLocalPosition L x (0 : Position)) 0 ∈ Ioi R := hZero.symm ▸ hx
  have hEq : (fun y : Position ↦ scatteringTrialPeriodicPair L f (torusProjectLocalPosition L x y)) =ᶠ[𝓝 0]
      fun _ ↦ c := by
    filter_upwards [hC.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hMem)] with y hy
    exact hSupp _ hy
  rw [scatteringTrialPeriodicGradient, hEq.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]

private theorem ae_torusDistance_zero_ne (L : SideLength) (r : ℝ) (hr : 0 ≤ r) :
    ∀ᵐ x : Torus L, torusDistance L x 0 ≠ r := by
  have h := volume_torusShell_le L 0 (a := r) (R := r) hr le_rfl
  have hNull : (volume : Measure (Torus L)) {x | torusDistance L x 0 = r} = 0 := by
    have hEqual : {x : Torus L | torusDistance L x 0 = r} = {x | r ≤ torusDistance L 0 x ∧ torusDistance L 0 x ≤ r} := by
      ext x
      simp only [mem_ofPred_eq, ← le_antisymm_iff, torusDistance_comm L 0 x, eq_comm]
    rw [hEqual]
    exact le_antisymm (by simpa only [sub_self, mul_zero, ENNReal.ofReal_zero] using h) zero_le
  exact compl_mem_ae_iff.2 hNull

/-- The periodic hard-sphere gradient equals the annulus gradient
almost everywhere, including its zero extension on the core. -/
theorem ae_hardSphereScatteringTrial_periodicGradient (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) :
    ∀ᵐ x : Torus L, scatteringTrialPeriodicGradient L (hardSphereScatteringProfile a R) x =
      scatteringTrialPeriodicPair L (scatteringTrialRadialGradient a R (hardSphereRadialExterior a R)) x := by
  filter_upwards [ae_torusDistance_zero_ne L a ha.le, ae_torusDistance_zero_ne L R (ha.trans haR).le]
    with x hxa hxR
  let r := torusDistance L x 0
  change scatteringTrialPeriodicGradient L (hardSphereScatteringProfile a R) x = _
  by_cases hx : r < a
  · have hC := continuous_torusDistance_projectLocalPosition L x
    have hZero : torusProjectLocalPosition L x (0 : Position) = x := by
      funext j
      change ((0 : ℝ) : AddCircle L.val) + x j = x j
      rw [AddCircle.coe_zero, zero_add]
    have hMem : torusDistance L (torusProjectLocalPosition L x (0 : Position)) 0 ∈ Iio a := hZero.symm ▸ hx
    have hEq : (fun y : Position ↦ scatteringTrialPeriodicPair L (hardSphereScatteringProfile a R)
        (torusProjectLocalPosition L x y)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [hC.continuousAt.eventually_mem (isOpen_Iio.mem_nhds hMem)] with y hy
      exact hardSphereScatteringProfile_eq_zero_of_le hy.le
    rw [scatteringTrialPeriodicGradient, hEq.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
    change 0 = (Ioo a R).indicator (fun t ↦ |deriv (hardSphereRadialExterior a R) t|) r
    exact (indicator_of_notMem (fun (h : r ∈ Ioo a R) ↦ hx.not_gt h.1) _).symm
  · by_cases hy : r < R
    · have hrad : r ∈ Ioo a R := ⟨(le_of_not_gt hx).lt_of_ne hxa.symm, hy⟩
      have hfEq : hardSphereScatteringProfile a R =ᶠ[𝓝 r] hardSphereRadialExterior a R := by
        filter_upwards [Ioo_mem_nhds hrad.1 hrad.2] with t ht
        exact hardSphereScatteringProfile_eq_exterior ha (Ioo_subset_Icc_self ht)
      have hf := (hasDerivAt_hardSphereRadialExterior a R (ha.trans hrad.1).ne').congr_of_eventuallyEq hfEq
      rw [scatteringTrialPeriodicGradient_eq_abs_deriv L x (ha.trans hrad.1) (hy.trans hR) hf.differentiableAt]
      change |deriv (hardSphereScatteringProfile a R) r| = scatteringTrialRadialGradient a R _ r
      rw [hfEq.deriv_eq, scatteringTrialRadialGradient, indicator_of_mem hrad]
    · have hy' : R < r := (le_of_not_gt hy).lt_of_ne hxR.symm
      rw [scatteringTrialPeriodicGradient_eq_zero_of_outer_lt L x
        (fun _ h ↦ hardSphereScatteringProfile_eq_one_of_outer_lt haR.le h) hy']
      exact (scatteringTrialRadialGradient_eq_zero_of_outer_lt a (hardSphereRadialExterior a R) hy').symm

/-- The bounded cutoff gradient equals the derivative of the normalized
regular solution in the active ball and vanishes outside it. -/
theorem ae_boundedScatteringTrial_periodicGradient (L : SideLength) {V : ℝ → ℝ} {C R₀ R : ℝ}
    (hMeas : Measurable V) (hV : ∀ r, V r ∈ Icc (0 : ℝ) C)
    (hR₀ : 0 < R₀) (hR : R₀ ≤ R) (hFits : R < L.val / 2) :
    ∀ᵐ x : Torus L, scatteringTrialPeriodicGradient L (boundedScatteringRadialCutoff V R) x =
      scatteringTrialPeriodicPair L (scatteringTrialRadialGradient 0 R (boundedScatteringRadialInterior V R)) x := by
  filter_upwards [ae_torusDistance_zero_ne L 0 le_rfl, ae_torusDistance_zero_ne L R (hR₀.trans_le hR).le]
    with x hx₀ hxR
  let r := torusDistance L x 0
  by_cases hx : r < R
  · have hrad : r ∈ Ioo (0 : ℝ) R := ⟨(Real.sqrt_nonneg _).lt_of_ne hx₀.symm, hx⟩
    have hfEq : boundedScatteringRadialCutoff V R =ᶠ[𝓝 r] boundedScatteringRadialInterior V R := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      exact ite_eq_left (mem_Iio.mp ht).le
    have hf := (boundedScatteringRadialInterior_hasDerivAt (R := R) hMeas hV hrad.1).congr_of_eventuallyEq hfEq
    rw [scatteringTrialPeriodicGradient_eq_abs_deriv L x hrad.1 (hx.trans hFits) hf.differentiableAt]
    change |deriv (boundedScatteringRadialCutoff V R) r| = scatteringTrialRadialGradient 0 R _ r
    rw [hfEq.deriv_eq, scatteringTrialRadialGradient, indicator_of_mem hrad]
  · have hx' : R < r := (le_of_not_gt hx).lt_of_ne hxR.symm
    rw [scatteringTrialPeriodicGradient_eq_zero_of_outer_lt L x (fun _ h ↦ boundedScatteringRadialCutoff_eq_one h) hx']
    exact (scatteringTrialRadialGradient_eq_zero_of_outer_lt 0 (boundedScatteringRadialInterior V R) hx').symm

end
end BoseEinstein
