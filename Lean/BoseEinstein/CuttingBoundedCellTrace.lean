import BoseEinstein.IdealAnnulusPhysicalBessel

/-!
# Euclidean form trials with bounded intra-cell interactions

The periodic extension through the fundamental chart retains the full
bounded pair form in addition to the norm and gradient form of the wave.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem measurable_project_configuration_cell (b : Box) : Measurable (projectConfiguration b) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact AddCircle.measurable_mk'.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

private theorem integral_supported_lifted_cell (b : Box) {G : LiftedConfiguration b → ℝ}
    (hG : Measurable G) (hS : Function.support G ⊆ fundamentalConfigurationInterior b) :
    (∫ X, G (liftConfiguration b X)) = ∫ Y, G Y := by
  rw [integral_comp_liftConfiguration_eq b hG.aestronglyMeasurable]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun Y hY ↦
    Function.notMem_support.mp (fun h ↦ hY (fundamentalConfigurationInterior_subset_box b (hS h))))

/-- Extend a compactly supported Euclidean wave as a bounded-interaction form test. -/
def boundedEuclideanCellSmoothTest (b : Box) (w : BoundedRepulsion) (F : LiftedConfiguration b → ℂ)
    (hF : ContDiff ℝ smoothOrder F) (hK : HasCompactSupport F)
    (hC : tsupport F ⊆ fundamentalConfigurationInterior b) : SmoothTest b (.bounded w) :=
  SmoothTest.ofContDiff b (.bounded w) (extendConfigurationCellWave b F)
    (contDiff_extendConfigurationCellWave b hF hK hC) (subset_univ _)

set_option maxHeartbeats 750000 in
/-- Euclidean Bessel trials contribute their norm, gradient energy and
bounded potential energy to the physical partition function. -/
theorem interactionPartitionFunction_ge_of_boundedEuclideanBesselTrials
    {Ω : Type*} [Fintype Ω] (b : Box) (w : BoundedRepulsion) (T : Temperature)
    (F : Ω → LiftedConfiguration b → ℂ)
    (hF : ∀ a, ContDiff ℝ smoothOrder (F a)) (hK : ∀ a, HasCompactSupport (F a))
    (hC : ∀ a, tsupport (F a) ⊆ fundamentalConfigurationInterior b)
    (hSymm : ∀ a (σ : Equiv.Perm (Fin b.particles)) X, F a (X ∘ σ) = F a X)
    (hB : ∀ x : ConfigurationL2 b,
      (∑ a, ‖⟪(boundedEuclideanCellSmoothTest b w (F a) (hF a) (hK a) (hC a)).jet.1, x⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2) :
    (∑ a, trialBoltzmannWeight T (∫ X, ‖F a X‖ ^ 2)
      ((∑ p : Direction b, ∫ X, ‖fderiv ℝ (F a) X (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2) +
        ∫ X, (Interaction.bounded w).pairEnergy b (projectConfiguration b X) * ‖F a X‖ ^ 2)) ≤
      interactionPartitionFunction b (.bounded w) T := by
  let v := Interaction.bounded w
  let f (a : Ω) := boundedEuclideanCellSmoothTest b w (F a) (hF a) (hK a) (hC a)
  have hRelabel (a : Ω) (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
      (f a).toFun (relabelConfiguration b σ X) = (f a).toFun X := by
    change F a (liftConfiguration b (relabelConfiguration b σ X)) = F a (liftConfiguration b X)
    have h : liftConfiguration b (relabelConfiguration b σ X) = liftConfiguration b X ∘ σ := by
      funext i j
      change liftedCoordinate b.side (relabelConfiguration b σ X i j) = liftedCoordinate b.side (X (σ i) j)
      rw [relabelConfiguration_apply]
    rw [h]
    exact hSymm a σ (liftConfiguration b X)
  let trial (a : Ω) := (f a).toBosonicFormTrial (hRelabel a)
  have hPhysical (a : Ω) : (formEmbedding b v (trial a)).val = (f a).jet.1 :=
    (f a).formEmbedding_toBosonicFormTrial (hRelabel a)
  have hNorm (a : Ω) : ‖formEmbedding b v (trial a)‖ ^ 2 = ∫ X, ‖F a X‖ ^ 2 := by
    change ‖(formEmbedding b v (trial a)).val‖ ^ 2 = _
    rw [hPhysical, SmoothTest.jet, norm_toLp_complex_sq]
    refine integral_supported_lifted_cell b ((hF a).continuous.norm.pow 2).measurable ?_
    intro X hX
    apply hC a (subset_closure _)
    intro hz
    exact hX (by simp [hz])
  have hDeriv (a : Ω) (p : Direction b) :
      ‖(f a).jet.2 p‖ ^ 2 = ∫ X, ‖fderiv ℝ (F a) X (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2 := by
    rw [SmoothTest.jet, norm_toLp_complex_sq]
    let e : LiftedConfiguration b := Pi.single p.1 (Pi.single p.2 1)
    simp_rw [show ∀ X, coordinateDerivative b (f a).toFun p X = fderiv ℝ (F a) (liftConfiguration b X) e from
      coordinateDerivative_extendConfigurationCellWave b (hK a) (hC a) p]
    refine integral_supported_lifted_cell b (((((hF a).continuous_fderiv (by simp)).clm_apply continuous_const).norm).pow 2).measurable ?_
    intro X hX
    apply hC a
    by_contra h
    apply hX
    change ‖fderiv ℝ (F a) X e‖ ^ 2 = 0
    rw [fderiv_of_notMem_tsupport ℝ h, zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hPot (a : Ω) : (∫ X, v.pairEnergy b X * ‖(f a).jet.1 X‖ ^ 2) =
      ∫ X, v.pairEnergy b (projectConfiguration b X) * ‖F a X‖ ^ 2 := by
    calc
      _ = ∫ X : Configuration b, v.pairEnergy b (projectConfiguration b (liftConfiguration b X)) *
          ‖F a (liftConfiguration b X)‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [(f a).memLp.coeFn_toLp] with X hX
        rw [project_liftConfiguration, show (f a).jet.1 X = F a (liftConfiguration b X) from hX]
      _ = _ := by
        refine integral_supported_lifted_cell b
          (((v.measurable_pairEnergy b).comp (measurable_project_configuration_cell b)).mul
            ((hF a).continuous.norm.pow 2).measurable) ?_
        intro X hX
        apply hC a (subset_closure _)
        intro hz
        exact hX (by simp [hz])
  have hEnergy (a : Ω) : quadraticEnergy b v (hilbertJetEquiv b (trial a).val) =
      (∑ p : Direction b, ∫ X, ‖fderiv ℝ (F a) X (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2) +
        ∫ X, v.pairEnergy b (projectConfiguration b X) * ‖F a X‖ ^ 2 := by
    change quadraticEnergy b v (hilbertJetEquiv b ((hilbertJetEquiv b).symm (f a).jet)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, quadraticEnergy, hPot]
    simp only [hDeriv]
  have hB' (x : BosonicL2 b) : (∑ a, ‖⟪formEmbedding b v (trial a), x⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2 := by
    change (∑ a, ‖⟪(formEmbedding b v (trial a)).val, x.val⟫_ℂ‖ ^ 2) ≤ ‖x.val‖ ^ 2
    simpa only [hPhysical] using hB x.val
  have h := interactionPartitionFunction_ge_of_besselFormTrials b v T trial
    (fun a ↦ quadraticEnergy b v (hilbertJetEquiv b (trial a).val)) hB' (fun _ ↦ le_rfl)
  simpa only [hNorm, hEnergy] using h

end
end BoseEinstein
