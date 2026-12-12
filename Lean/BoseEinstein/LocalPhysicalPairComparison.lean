import BoseEinstein.LocalTorusPositionChart
import BoseEinstein.LocalCubeFreeze
import BoseEinstein.CuttingPotentialTransplant

/-!
# Comparing local Cartesian pairs with the physical interaction
-/

namespace BoseEinstein

open Function MeasureTheory Set

noncomputable section

/-- The Cartesian comparison potential of a pair of lifted torus positions. -/
def localTorusRadialPairValue (b : Box) (f : ℝ → ℝ) (u : ℝ) (i j : Fin b.particles)
    (X : Configuration b) : ℝ :=
  localScaledRadialPotential f u (localTorusPositionLift b.side (X j)) (localTorusPositionLift b.side (X i))

theorem measurable_localTorusRadialPairValue (b : Box) (f : ℝ → ℝ) (hf : Measurable f)
    (u : ℝ) (i j : Fin b.particles) : Measurable (localTorusRadialPairValue b f u i j) := by
  have hLift := (measurePreserving_localTorusPositionLift b.side).measurable
  have hPosition (k : Fin b.particles) : Measurable (fun X : Configuration b ↦ localTorusPositionLift b.side (X k)) :=
    hLift.comp (measurable_pi_apply k)
  have hD := (hPosition i).sub (hPosition j)
  exact measurable_const.mul (hf.comp ((continuous_positionDisplacementNorm.measurable.comp hD).div_const u))

theorem localTorusRadialPairValue_nonneg (b : Box) (f : ℝ → ℝ) (hf : ∀ r, 0 ≤ f r)
    (u : ℝ) (i j : Fin b.particles) (X : Configuration b) : 0 ≤ localTorusRadialPairValue b f u i j X :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg u)) (hf _)

theorem norm_localTorusRadialPairValue_le (b : Box) (f : ℝ → ℝ) {M : ℝ} (hM : ∀ r, ‖f r‖ ≤ M)
    (u : ℝ) (i j : Fin b.particles) (X : Configuration b) :
    ‖localTorusRadialPairValue b f u i j X‖ ≤ (u ^ 2)⁻¹ * M := by
  unfold localTorusRadialPairValue localScaledRadialPotential
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg u))]
  exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.2 (sq_nonneg u))

/-- The unperiodized local potential is one term in the physical
periodized repulsion. -/
theorem localScaledRadialPotential_le_periodized_of_profile (L : SideLength) (v : BoundedRepulsion)
    (f : ℝ → ℝ) (u : ℝ) (hProfile : ∀ z : Fin 3 → ℝ,
      v.value (WithLp.toLp 2 z) = (u ^ 2)⁻¹ * f (positionDisplacementNorm z / u)) (x y : Fin 3 → ℝ) :
    localScaledRadialPotential f u y x ≤ v.periodize L (localTorusPositionProject L x - localTorusPositionProject L y) := by
  rw [localScaledRadialPotential, ← hProfile, ← localTorusPositionProject_sub]
  exact boundedRepulsion_le_periodize_coe v L (x - y)

theorem localTorusRadialPairValue_le_periodized_of_profile (b : Box) (v : BoundedRepulsion)
    (f : ℝ → ℝ) (u : ℝ) (hProfile : ∀ z : Fin 3 → ℝ,
      v.value (WithLp.toLp 2 z) = (u ^ 2)⁻¹ * f (positionDisplacementNorm z / u))
    (i j : Fin b.particles) (X : Configuration b) :
    localTorusRadialPairValue b f u i j X ≤ v.periodize b.side (X i - X j) := by
  simpa only [localTorusPositionProject_lift, localTorusRadialPairValue] using
    localScaledRadialPotential_le_periodized_of_profile b.side v f u hProfile
      (localTorusPositionLift b.side (X i)) (localTorusPositionLift b.side (X j))

private theorem notMem_hardSphereDomain_of_torusDistance_le (b : Box) {a : ℝ}
    {X : Configuration b} {i j : Fin b.particles} (hij : i ≠ j)
    (hDist : torusDistance b.side (X i) (X j) ≤ a) : X ∉ hardSphereDomain b a := by
  intro hAllowed
  have hAll := (mem_hardSphereDomain b a X).1 hAllowed
  have hGap : a < torusDistance b.side (X i) (X j) := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hAll i j hlt
    · rw [torusDistance_comm]
      exact hAll j i hgt
  exact (not_lt_of_ge hDist) hGap

private theorem notMem_hardSphereDomain_of_liftedDistance_le (b : Box) {a : ℝ}
    (Z : LiftedConfiguration b) {i j : Fin b.particles} (hij : i ≠ j)
    (hDist : positionDisplacementNorm (Z i - Z j) ≤ a) : projectConfiguration b Z ∉ hardSphereDomain b a :=
  notMem_hardSphereDomain_of_torusDistance_le b hij
    ((torusDistance_localTorusPositionProject_le b.side (Z i) (Z j)).trans hDist)

/-- A bounded local profile in the excluded hard core has zero quadratic
form on a hard-sphere test wave. -/
theorem localScaledRadialPotential_hardSphereWave_zero (b : Box) (a : {a : ℝ // 0 < a})
    (ψ : SmoothTest b (.hardSphere a)) (V : ℝ → ℝ) {u R : ℝ} (hu : 0 < u) (hRad : u * R ≤ a.val)
    (hV : ∀ r, R < r → V r = 0) (Z : LiftedConfiguration b)
    {i j : Fin b.particles} (hij : i ≠ j) :
    localScaledRadialPotential V u (Z j) (Z i) * ‖ψ.toFun (projectConfiguration b Z)‖ ^ 2 = 0 := by
  by_cases h : R < positionDisplacementNorm (Z i - Z j) / u
  · rw [localScaledRadialPotential, hV _ h, mul_zero, zero_mul]
  have hSmall : positionDisplacementNorm (Z i - Z j) ≤ a.val := by
    have h := (div_le_iff₀ hu).1 (le_of_not_gt h)
    exact h.trans (by simpa only [mul_comm R u] using hRad)
  have hBad := notMem_hardSphereDomain_of_liftedDistance_le b Z hij hSmall
  have hZero : ψ.toFun (projectConfiguration b Z) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx ↦ hBad (ψ.support_allowed hx))
  rw [hZero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]

/-- A comparison potential supported inside the forbidden core vanishes against
the density of every hard-sphere form-domain wave. -/
theorem localTorusRadialPairValue_mul_hardSphereDensity_ae_zero (b : Box) (a : {a : ℝ // 0 < a})
    (w : Jet b) (hw : w ∈ formDomain b (.hardSphere a)) (f : ℝ → ℝ) {u R : ℝ} (hu : 0 < u)
    (hRad : u * R ≤ a.val) (hf : ∀ r, R < r → f r = 0) {i j : Fin b.particles} (hij : i ≠ j) :
    (fun X ↦ localTorusRadialPairValue b f u i j X * ‖w.1 X‖ ^ 2) =ᵐ[volume] 0 := by
  obtain ⟨ψ, hψ⟩ := formDomain_supported_hardSphere b a w hw
  filter_upwards [(mem_hardSphereSubmodule b a.val ψ.val).1 ψ.property] with X hX
  let x := localTorusPositionLift b.side (X i)
  let y := localTorusPositionLift b.side (X j)
  change localScaledRadialPotential f u y x * ‖w.1 X‖ ^ 2 = 0
  by_cases h : R < positionDisplacementNorm (x - y) / u
  · rw [localScaledRadialPotential, hf _ h, mul_zero, zero_mul]
  have hSmall : positionDisplacementNorm (x - y) ≤ a.val :=
    ((div_le_iff₀ hu).1 (le_of_not_gt h)).trans (by simpa only [mul_comm R u] using hRad)
  have hDist : torusDistance b.side (X i) (X j) ≤ a.val := by
    simpa only [x, y, localTorusPositionProject_lift] using
      (torusDistance_localTorusPositionProject_le b.side x y).trans hSmall
  rw [← hψ, hX (notMem_hardSphereDomain_of_torusDistance_le b hij hDist), norm_zero,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]

end
end BoseEinstein
