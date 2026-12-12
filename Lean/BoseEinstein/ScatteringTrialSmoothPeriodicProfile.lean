import BoseEinstein.ScatteringTrialPhysicalMultiplier
import BoseEinstein.ScatteringTrialPeriodicGradient
import BoseEinstein.ScatteringTrialHardSphereSmoothing

/-!
# Smooth periodic profiles from radial cutoffs

Near the support of the radial variation, a translated Euclidean chart
reproduces the radius. Outside that region the periodic lift is constant.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Project a Cartesian displacement onto the position torus. -/
def projectScatteringDisplacement (L : SideLength) (x : Fin 3 → ℝ) : Torus L :=
  fun j ↦ (x j : AddCircle L.val)

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_scatteringDisplacementRadius (L : SideLength) :
    Continuous (fun x : Fin 3 → ℝ ↦ torusDistance L (projectScatteringDisplacement L x) 0) := by
  have hπ : Continuous (projectScatteringDisplacement L) := continuous_pi fun j ↦
    (AddCircle.continuous_mk' L.val).comp (continuous_apply j)
  let P (x : Fin 3 → ℝ) : Torus L × Torus L := (projectScatteringDisplacement L x, 0)
  let d (z : Torus L × Torus L) := torusDistance L z.1 z.2
  change Continuous (d ∘ P)
  exact (continuous_torusDistance L : Continuous d).comp (hπ.prodMk continuous_const : Continuous P)

private def scatteringTrialCenteredChart (L : SideLength) (x y : Fin 3 → ℝ) : Position :=
  centeredPosition L (projectScatteringDisplacement L x) +
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm (y - x)

@[simp] private theorem scatteringTrialCenteredChart_self (L : SideLength) (x : Fin 3 → ℝ) :
    scatteringTrialCenteredChart L x x = centeredPosition L (projectScatteringDisplacement L x) := by
  simp [scatteringTrialCenteredChart]

private theorem eventuallyEq_scatteringTrialPeriodicPair_lift (L : SideLength) (f : ℝ → ℝ)
    (x : Fin 3 → ℝ) (hx : torusDistance L (projectScatteringDisplacement L x) 0 < L.val / 2) :
    (fun y : Fin 3 → ℝ ↦ scatteringTrialPeriodicPair L f (projectScatteringDisplacement L y))
      =ᶠ[𝓝 x] fun y ↦ f ‖scatteringTrialCenteredChart L x y‖ := by
  let H := scatteringTrialCenteredChart L x
  have hH : Continuous H := by
    unfold H scatteringTrialCenteredChart
    exact continuous_const.add ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
      (continuous_id.sub continuous_const))
  have hProject (y : Fin 3 → ℝ) : torusProjectLocalPosition L 0 (H y) = projectScatteringDisplacement L y := by
    funext j
    change (((centeredPosition L (projectScatteringDisplacement L x) j + (y j - x j)) : ℝ) : AddCircle L.val) + 0 =
      (y j : AddCircle L.val)
    have hp : (centeredPosition L (projectScatteringDisplacement L x) j : AddCircle L.val) =
      (x j : AddCircle L.val) := centralCoordinate_projects L (projectScatteringDisplacement L x j)
    rw [add_zero, AddCircle.coe_add, hp, AddCircle.coe_sub]
    abel
  have hNorm : ‖H x‖ < L.val / 2 := by
    rw [show H x = _ from scatteringTrialCenteredChart_self L x, ← torusDistance_zero_eq_norm_centeredPosition]
    exact hx
  filter_upwards [hH.norm.continuousAt.eventually_mem (Iio_mem_nhds hNorm)] with y hy
  change ‖H y‖ < L.val / 2 at hy
  change f (torusDistance L (projectScatteringDisplacement L y) 0) = f ‖H y‖
  rw [← hProject y, torusDistance_projectLocalPosition_center_eq L 0 _ hy.le]

/-- A smooth Euclidean radial lift with a constant outer tail descends
to a smooth periodic lift when the cutoff is less than half a period. -/
theorem contDiff_scatteringTrialPeriodicPair_lift (L : SideLength) {f : ℝ → ℝ} {R c : ℝ}
    (hR : R < L.val / 2) (hf : ContDiff ℝ smoothOrder (fun z : Position ↦ f ‖z‖))
    (hTail : ∀ r, R < r → f r = c) :
    ContDiff ℝ smoothOrder (fun x : Fin 3 → ℝ ↦
      scatteringTrialPeriodicPair L f (projectScatteringDisplacement L x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let z := projectScatteringDisplacement L x
  by_cases hx : R < torusDistance L z 0
  · have hEq : (fun y : Fin 3 → ℝ ↦ scatteringTrialPeriodicPair L f (projectScatteringDisplacement L y))
        =ᶠ[𝓝 x] fun _ ↦ c := by
      filter_upwards [(continuous_scatteringDisplacementRadius L).continuousAt.eventually_mem (Ioi_mem_nhds hx)]
        with y hy
      exact hTail _ hy
    exact contDiffAt_const.congr_of_eventuallyEq hEq
  · let H := scatteringTrialCenteredChart L x
    have hH : ContDiff ℝ smoothOrder H := by
      unfold H scatteringTrialCenteredChart
      exact contDiff_const.add ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
        (contDiff_id.sub contDiff_const))
    have hEq := eventuallyEq_scatteringTrialPeriodicPair_lift L f x ((le_of_not_gt hx).trans_lt hR)
    exact (hf.contDiffAt.comp x hH.contDiffAt).congr_of_eventuallyEq hEq

/-- The radial differential in a local Cartesian displacement chart. -/
def scatteringTrialLocalRadialDifferential (L : SideLength) (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (fderiv ℝ (fun z : Position ↦ ‖z‖) (centeredPosition L (projectScatteringDisplacement L x))).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap

theorem norm_scatteringTrialLocalRadialDifferential_le (L : SideLength) (x : Fin 3 → ℝ) :
    ‖scatteringTrialLocalRadialDifferential L x‖ ≤
      ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap‖ := by
  unfold scatteringTrialLocalRadialDifferential
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_of_le_one_left (norm_nonneg _)
  have h : LipschitzWith 1 (fun z : Position ↦ ‖z‖) := lipschitzWith_one_norm
  exact norm_fderiv_le_of_lipschitz ℝ h

/-- The Cartesian differential factors into the radial derivative and
the same local directional differential for every smoothing index. -/
theorem fderiv_scatteringTrialPeriodicPair_lift (L : SideLength) {f : ℝ → ℝ} {R c₀ c₁ : ℝ}
    (hR : R < L.val / 2) (hf : Differentiable ℝ f)
    (hCore : f =ᶠ[𝓝 0] fun _ ↦ c₀) (hTail : ∀ r, R < r → f r = c₁) (x : Fin 3 → ℝ) :
    fderiv ℝ (fun y : Fin 3 → ℝ ↦ scatteringTrialPeriodicPair L f (projectScatteringDisplacement L y)) x =
      deriv f (torusDistance L (projectScatteringDisplacement L x) 0) • scatteringTrialLocalRadialDifferential L x := by
  let J (y : Fin 3 → ℝ) := torusDistance L (projectScatteringDisplacement L y) 0
  let r := J x
  change fderiv ℝ (f ∘ J) x = deriv f r • scatteringTrialLocalRadialDifferential L x
  have hC : Continuous J := continuous_scatteringDisplacementRadius L
  by_cases hOuter : R < r
  · have hEq : f =ᶠ[𝓝 r] fun _ ↦ c₁ := by
      filter_upwards [Ioi_mem_nhds hOuter] with t ht
      exact hTail _ ht
    have hFEq : f ∘ J =ᶠ[𝓝 x] fun _ ↦ c₁ := hC.continuousAt.eventually hEq
    rw [hFEq.fderiv_eq, fderiv_fun_const, Pi.zero_apply, hEq.deriv_eq, deriv_const, zero_smul]
  · by_cases hr : r = 0
    · have hEq : f =ᶠ[𝓝 r] fun _ ↦ c₀ := hr.symm ▸ hCore
      have hFEq : f ∘ J =ᶠ[𝓝 x] fun _ ↦ c₀ := hC.continuousAt.eventually hEq
      rw [hFEq.fderiv_eq, fderiv_fun_const, Pi.zero_apply, hEq.deriv_eq, deriv_const, zero_smul]
    · let p := centeredPosition L (projectScatteringDisplacement L x)
      let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
      let H := scatteringTrialCenteredChart L x
      have hH : HasFDerivAt H E x := by
        change HasFDerivAt (fun y ↦ p + E (y - x)) E x
        simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
          ((E.hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const x)).const_add p
      have hHx : H x = p := scatteringTrialCenteredChart_self L x
      have hp : r = ‖p‖ := torusDistance_zero_eq_norm_centeredPosition L _
      have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp (hp ▸ hr)
      have hNorm : HasFDerivAt (fun y : Position ↦ ‖y‖)
          (fderiv ℝ (fun y : Position ↦ ‖y‖) p) (H x) := by
        rw [hHx]
        exact (differentiableAt_id.norm ℝ hp₀).hasFDerivAt
      have hEq := eventuallyEq_scatteringTrialPeriodicPair_lift L f x ((le_of_not_gt hOuter).trans_lt hR)
      change (f ∘ J) =ᶠ[𝓝 x] (f ∘ (fun y : Position ↦ ‖y‖) ∘ H) at hEq
      have hF : HasDerivAt f (deriv f r) (((fun y : Position ↦ ‖y‖) ∘ H) x) := by
        simp only [Function.comp_apply, hHx, ← hp]
        exact (hf r).hasDerivAt
      rw [hEq.fderiv_eq]
      exact (hF.comp_hasFDerivAt x (hNorm.comp x hH)).fderiv

private theorem contDiff_hardSphereTrialRadialApprox_norm {a R : ℝ} (ha : 0 < a) (k : ℕ) :
    ContDiff ℝ smoothOrder (fun x : Position ↦ hardSphereTrialRadialApprox a R k ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hEq : (fun x : Position ↦ hardSphereTrialRadialApprox a R k ‖x‖) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually_mem (Iio_mem_nhds
        (show ‖(0 : Position)‖ < a by simpa only [norm_zero] using ha))] with y hy
      exact hardSphereTrialRadialApprox_zero_of_le k (mem_Iio.mp hy).le
    exact contDiffAt_const.congr_of_eventuallyEq hEq
  · exact (contDiff_hardSphereTrialRadialApprox ha k).contDiffAt.comp x
      (contDiffAt_id.norm ℝ hx)

/-- The smooth hard-sphere factors can be used directly by the existing
bosonic multiplier and occupation form constructions. -/
def hardSphereScatteringTrialApproxProfile (L : SideLength) {a R : ℝ}
    (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) (k : ℕ) : ScatteringTrialProfile L where
  value := scatteringTrialPeriodicPair L (hardSphereTrialRadialApprox a R k)
  even := scatteringTrialPeriodicPair_even L _
  range := scatteringTrialPeriodicPair_mem_Icc L (fun r _ ↦ hardSphereTrialRadialApprox_mem_Icc ha haR k r)
  smooth := contDiff_scatteringTrialPeriodicPair_lift L hR (contDiff_hardSphereTrialRadialApprox_norm ha k)
    (fun _ hr ↦ hardSphereTrialRadialApprox_one_of_ge ha haR k hr.le)

theorem hardSphereScatteringTrialApproxProfile_admissible (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) (k : ℕ)
    (aPhys : {t : ℝ // 0 < t}) (hPhys : aPhys.val < a) :
    (hardSphereScatteringTrialApproxProfile L ha haR hR k).admissible (.hardSphere aPhys) :=
  ⟨a, hPhys, fun _ hx ↦ hardSphereTrialRadialApprox_zero_of_le k hx⟩

theorem tendsto_hardSphereScatteringTrialApproxProfile_value (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) (x : Torus L) :
    Tendsto (fun k ↦ (hardSphereScatteringTrialApproxProfile L ha haR hR k).value x) atTop
      (𝓝 (scatteringTrialPeriodicPair L (hardSphereScatteringProfile a R) x)) :=
  tendsto_hardSphereTrialRadialApprox ha haR _

set_option backward.isDefEq.respectTransparency false in
private theorem scatteringTrialPeriodicGradient_eq_zero_of_radial_const (L : SideLength)
    {f : ℝ → ℝ} {c : ℝ} (x : Torus L) (hf : f =ᶠ[𝓝 (torusDistance L x 0)] fun _ ↦ c) :
    scatteringTrialPeriodicGradient L f x = 0 := by
  let P (y : Position) : Torus L × Torus L := (torusProjectLocalPosition L x y, 0)
  let d (z : Torus L × Torus L) := torusDistance L z.1 z.2
  have h1 : Continuous (torusProjectLocalPosition L x) := continuous_pi fun j ↦
    ((AddCircle.continuous_mk' L.val).comp (PiLp.continuous_apply 2 _ j)).add continuous_const
  have hC : Continuous (d ∘ P) :=
    (continuous_torusDistance L : Continuous d).comp (h1.prodMk continuous_const : Continuous P)
  have hP : torusProjectLocalPosition L x (0 : Position) = x := by
    funext j
    change ((0 : ℝ) : AddCircle L.val) + x j = x j
    rw [AddCircle.coe_zero, zero_add]
  have hz : (d ∘ P) 0 = torusDistance L x 0 := by
    change torusDistance L (torusProjectLocalPosition L x 0) 0 = torusDistance L x 0
    rw [hP]
  have hEq : (fun y : Position ↦ scatteringTrialPeriodicPair L f (torusProjectLocalPosition L x y))
      =ᶠ[𝓝 0] fun _ ↦ c := by
    exact (show Tendsto (d ∘ P) (𝓝 0) (𝓝 (torusDistance L x 0)) from hz ▸ hC.continuousAt).eventually hf
  rw [scatteringTrialPeriodicGradient, hEq.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]

/-- A smooth radial factor that is constant near zero and outside its
cutoff has the radial derivative norm on the entire torus. -/
theorem scatteringTrialPeriodicGradient_eq_abs_deriv_of_constant_ends (L : SideLength)
    {f : ℝ → ℝ} {R c₀ c₁ : ℝ} (hR : R < L.val / 2) (hf : Differentiable ℝ f)
    (hCore : f =ᶠ[𝓝 0] fun _ ↦ c₀) (hTail : ∀ r, R < r → f r = c₁) (x : Torus L) :
    scatteringTrialPeriodicGradient L f x = |deriv f (torusDistance L x 0)| := by
  let r := torusDistance L x 0
  change scatteringTrialPeriodicGradient L f x = |deriv f r|
  by_cases hOuter : R < r
  · have hEq : f =ᶠ[𝓝 r] fun _ ↦ c₁ := by
      filter_upwards [Ioi_mem_nhds hOuter] with t ht
      exact hTail _ ht
    rw [scatteringTrialPeriodicGradient_eq_zero_of_radial_const L x hEq, hEq.deriv_eq, deriv_const, abs_zero]
  · by_cases hPos : 0 < r
    · exact scatteringTrialPeriodicGradient_eq_abs_deriv L x hPos ((le_of_not_gt hOuter).trans_lt hR) (hf r)
    · have hr : r = 0 := le_antisymm (le_of_not_gt hPos) (Real.sqrt_nonneg _)
      have hEq : f =ᶠ[𝓝 r] fun _ ↦ c₀ := hr.symm ▸ hCore
      rw [scatteringTrialPeriodicGradient_eq_zero_of_radial_const L x hEq, hEq.deriv_eq, deriv_const, abs_zero]

/-- The lifted derivatives of all smooth hard-sphere profiles are the
normalized radial derivatives, including their zero values at the core
center and outside the cutoff. -/
theorem hardSphereScatteringTrialApprox_periodicGradient (L : SideLength)
    {a R : ℝ} (ha : 0 < a) (haR : a < R) (hR : R < L.val / 2) (k : ℕ) (x : Torus L) :
    scatteringTrialPeriodicGradient L (hardSphereTrialRadialApprox a R k) x =
      deriv (hardSphereTrialRadialApprox a R k) (torusDistance L x 0) := by
  have hCore : hardSphereTrialRadialApprox a R k =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds ha] with t ht
    exact hardSphereTrialRadialApprox_zero_of_le k ht.le
  rw [scatteringTrialPeriodicGradient_eq_abs_deriv_of_constant_ends L hR
    ((contDiff_hardSphereTrialRadialApprox ha k).differentiable (by simp)) hCore
    (fun _ ht ↦ hardSphereTrialRadialApprox_one_of_ge ha haR k ht.le)]
  apply abs_of_nonneg
  rw [(hasDerivAt_hardSphereTrialRadialApprox ha k _).deriv]
  exact div_nonneg (hardSphereTrialGradientApprox_nonneg ha haR k _)
    (intervalIntegral.integral_nonneg_of_forall haR.le (hardSphereTrialGradientApprox_nonneg ha haR k))

end
end BoseEinstein
