import BoseEinstein.IdealAnnulusPeriodicCell
import BoseEinstein.IdealAnnulusSmoothTrials
import BoseEinstein.IdealAnnulusCommonCutoff

/-!
# Physical trace bounds from Euclidean cell waves

A compactly supported Euclidean wave extends to a periodic smooth form
trial without changing its squared norm or its Cartesian derivative norms.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem norm_toLp_complex_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℂ} (hF : MemLp F 2 μ) :
    ‖hF.toLp F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  have hInner : ⟪hF.toLp F, hF.toLp F⟫_ℂ = ((∫ x, ‖F x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hInner]
  rfl

theorem fundamentalConfigurationInterior_subset_box (b : Box) :
    fundamentalConfigurationInterior b ⊆ fundamentalConfigurationBox b := by
  intro X hX
  exact mem_univ_pi.2 fun i ↦ mem_univ_pi.2 fun j ↦ ⟨(hX i j).1.le, (hX i j).2⟩

private theorem supportedCellIntegral_eq (b : Box) {F : LiftedConfiguration b → ℝ}
    (hF : AEStronglyMeasurable F ((volume : Measure (LiftedConfiguration b)).restrict (fundamentalConfigurationBox b)))
    (hSup : Function.support F ⊆ fundamentalConfigurationBox b) :
    (∫ X, F (liftConfiguration b X)) = ∫ X, F X := by
  rw [integral_comp_liftConfiguration_eq b hF]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX ↦ Function.notMem_support.1 fun h ↦ hX (hSup h)

/-- The physical form test obtained by extending a separated Euclidean wave. -/
def euclideanCellSmoothTest (b : Box) (v : Interaction) (F : LiftedConfiguration b → ℂ)
    (hF : ContDiff ℝ smoothOrder F) (hK : HasCompactSupport F)
    (hC : tsupport F ⊆ fundamentalConfigurationInterior b)
    (hSep : ∀ X ∈ tsupport F, ∀ i j, i ≠ j →
      confinementRange v < torusDistance b.side (projectConfiguration b X i) (projectConfiguration b X j)) :
    SmoothTest b v := by
  refine SmoothTest.ofContDiff b v (extendConfigurationCellWave b F)
    (contDiff_extendConfigurationCellWave b hF hK hC) ?_
  intro X hX
  obtain ⟨Y, hY, rfl⟩ := tsupport_extendConfigurationCellWave_subset b hK hX
  cases v with
  | bounded w => exact mem_univ _
  | hardSphere a =>
    exact (mem_hardSphereDomain_iff_ne b a.val (projectConfiguration b Y)).2 (hSep Y hY)

@[simp] theorem euclideanCellSmoothTest_toFun (b : Box) (v : Interaction) (F : LiftedConfiguration b → ℂ)
    (hF : ContDiff ℝ smoothOrder F) (hK : HasCompactSupport F)
    (hC : tsupport F ⊆ fundamentalConfigurationInterior b)
    (hSep : ∀ X ∈ tsupport F, ∀ i j, i ≠ j →
      confinementRange v < torusDistance b.side (projectConfiguration b X i) (projectConfiguration b X j)) :
    (euclideanCellSmoothTest b v F hF hK hC hSep).toFun = F ∘ liftConfiguration b := rfl

/-- A Euclidean trial family with the Bessel property on its lifted
configuration wavefunctions contributes its Euclidean norm and kinetic
energy to the physical trace. -/
theorem interactionPartitionFunction_ge_of_euclideanCellTrials {Ω : Type*} [Fintype Ω]
    (b : Box) (v : Interaction) (T : Temperature) (F : Ω → LiftedConfiguration b → ℂ)
    (hF : ∀ a, ContDiff ℝ smoothOrder (F a)) (hK : ∀ a, HasCompactSupport (F a))
    (hC : ∀ a, tsupport (F a) ⊆ fundamentalConfigurationInterior b)
    (hSymm : ∀ a (σ : Equiv.Perm (Fin b.particles)) X, F a (X ∘ σ) = F a X)
    (hSep : ∀ a, ∀ X ∈ tsupport (F a), ∀ i j, i ≠ j →
      confinementRange v < torusDistance b.side (projectConfiguration b X i) (projectConfiguration b X j))
    (hB : ∀ x : ConfigurationL2 b,
      (∑ a, ‖⟪(euclideanCellSmoothTest b v (F a) (hF a) (hK a) (hC a) (hSep a)).jet.1, x⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2) :
    (∑ a, trialBoltzmannWeight T (∫ X, ‖F a X‖ ^ 2)
      (∑ p : Direction b, ∫ X, ‖fderiv ℝ (F a) X (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2)) ≤
      interactionPartitionFunction b v T := by
  let f (a : Ω) := euclideanCellSmoothTest b v (F a) (hF a) (hK a) (hC a) (hSep a)
  have hRelabel (a : Ω) (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
      (f a).toFun (relabelConfiguration b σ X) = (f a).toFun X := by
    change F a (liftConfiguration b (relabelConfiguration b σ X)) = F a (liftConfiguration b X)
    have h : liftConfiguration b (relabelConfiguration b σ X) = liftConfiguration b X ∘ σ := by
      funext i j
      change liftedCoordinate b.side (relabelConfiguration b σ X i j) = liftedCoordinate b.side (X (σ i) j)
      rw [relabelConfiguration_apply]
    rw [h]
    exact hSymm a σ (liftConfiguration b X)
  have hSeparated (a : Ω) (X : Configuration b) (hX : X ∈ Function.support (f a).toFun)
      (i j : Fin b.particles) (hij : i ≠ j) : confinementRange v < torusDistance b.side (X i) (X j) := by
    have hY : liftConfiguration b X ∈ tsupport (F a) := subset_closure hX
    have h := hSep a (liftConfiguration b X) hY i j hij
    rwa [project_liftConfiguration] at h
  have hNorm (a : Ω) : ‖(f a).jet.1‖ ^ 2 = ∫ X, ‖F a X‖ ^ 2 := by
    rw [SmoothTest.jet, norm_toLp_complex_sq]
    refine supportedCellIntegral_eq b ((hF a).continuous.norm.pow 2).aestronglyMeasurable ?_
    intro X hX
    apply fundamentalConfigurationInterior_subset_box b (hC a (subset_closure _))
    intro hz
    apply hX
    change ‖F a X‖ ^ 2 = 0
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hDeriv (a : Ω) (p : Direction b) :
      ‖(f a).jet.2 p‖ ^ 2 = ∫ X, ‖fderiv ℝ (F a) X (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2 := by
    rw [SmoothTest.jet, norm_toLp_complex_sq]
    let e : LiftedConfiguration b := Pi.single p.1 (Pi.single p.2 1)
    simp_rw [show ∀ X, coordinateDerivative b (f a).toFun p X = fderiv ℝ (F a) (liftConfiguration b X) e from
      coordinateDerivative_extendConfigurationCellWave b (hK a) (hC a) p]
    refine supportedCellIntegral_eq b (((((hF a).continuous_fderiv (by simp)).clm_apply continuous_const).norm).pow 2).aestronglyMeasurable ?_
    intro X hX
    apply fundamentalConfigurationInterior_subset_box b (hC a _)
    by_contra h
    apply hX
    change ‖fderiv ℝ (F a) X e‖ ^ 2 = 0
    rw [fderiv_of_notMem_tsupport ℝ h, zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have h := interactionPartitionFunction_ge_of_smoothBesselTrials b v T f
    (fun a ↦ ∑ p : Direction b, ‖(f a).jet.2 p‖ ^ 2) hRelabel hSeparated hB (fun _ ↦ le_rfl)
  simpa only [hNorm, hDeriv] using h

end
end BoseEinstein
