import BoseEinstein.FourierOccupationLimit
import BoseEinstein.InteractionEnergy
import BoseEinstein.SharpScatteringErrorAbsorptionEnergy

/-!
# Closure of sharp scattering inequalities in a particle sector

Finite Fourier sums recover the high kinetic energy and all four low
momentum moments. The interaction and isolated shell observable are
bounded quadratic forms in a fixed particle sector.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped InnerProductSpace Topology

noncomputable section

/-- The three weighted low momentum terms for the frozen derivative in a
finite Fourier wave. The gradient uses `j = 0` and the Hessian uses `j = 1`. -/
def finiteFourierScatteringWeightedMoment (b : Box) (S : Finset (ModeAssignment b.particles))
    (c : ModeAssignment b.particles → ℂ) (P l : ℝ) (j : ℕ) : ℝ :=
  finiteFourierOccupationExpectation b S c (lowMomentumMoment b.side P j) +
    l ^ 2 * finiteFourierOccupationExpectation b S c (lowMomentumMoment b.side P (j + 1)) +
    l ^ 4 * finiteFourierOccupationExpectation b S c (lowMomentumMoment b.side P (j + 2))

/-- The same weighted low momentum terms for an arbitrary form-domain wave. -/
def configurationScatteringWeightedMoment (b : Box) (ψ : ConfigurationL2 b) (P l : ℝ)
    (j : ℕ) : ℝ :=
  configurationOccupationExpectation b ψ (lowMomentumMoment b.side P j) +
    l ^ 2 * configurationOccupationExpectation b ψ (lowMomentumMoment b.side P (j + 1)) +
    l ^ 4 * configurationOccupationExpectation b ψ (lowMomentumMoment b.side P (j + 2))

/-- An additive occupation expectation converges along finite Fourier sums
whenever its weighted Fourier coefficients are summable. -/
theorem tendsto_finiteFourierOccupationExpectation (b : Box) (ψ : ConfigurationL2 b)
    (g : Mode → ℝ)
    (h : Summable (fun k ↦ ‖(configurationFourierBasis b).repr ψ k‖ ^ 2 *
      occupationGapEnergy g (assignmentOccupation k).counts)) :
    Tendsto (fun S : Finset (ModeAssignment b.particles) ↦
      finiteFourierOccupationExpectation b S (fun k ↦ (configurationFourierBasis b).repr ψ k) g)
      atTop (𝓝 (configurationOccupationExpectation b ψ g)) :=
  h.hasSum

theorem tendsto_finiteFourierScatteringWeightedMoment (b : Box) (w : Jet b)
    (hw : HasFourierGradient b w) {P : ℝ} (hP : 0 ≤ P) (l : ℝ) (j : ℕ) :
    Tendsto (fun S : Finset (ModeAssignment b.particles) ↦
      finiteFourierScatteringWeightedMoment b S (fun k ↦ (configurationFourierBasis b).repr w.1 k)
        P l j) atTop (𝓝 (configurationScatteringWeightedMoment b w.1 P l j)) := by
  have h (i : ℕ) := tendsto_finiteFourierOccupationExpectation b w.1 (lowMomentumMoment b.side P i)
    (configurationOccupationExpectation_low_summable b w hw hP i)
  exact ((h j).add ((h (j + 1)).const_mul (l ^ 2))).add ((h (j + 2)).const_mul (l ^ 4))

/-- The finite Fourier sharp scattering estimate extends to every wave in
the kinetic form domain. The bounded operator can be the isolated shell
operator, and the coefficients of the error terms are preserved. -/
theorem sharpScattering_formDomain_of_polynomial (b : Box) (v : BoundedRepulsion)
    (A : ConfigurationL2 b →L[ℂ] ConfigurationL2 b) {P : ℝ} (hP : 0 ≤ P)
    (ε S₀ q a l C₁ C₂ κ : ℝ)
    (hPoly : ∀ (S : Finset (ModeAssignment b.particles)) (c : ModeAssignment b.particles → ℂ),
      let ψ : ConfigurationL2 b := ∑ k ∈ S, c k • configurationFourierBasis b k
      (1 - ε) ^ 2 * a * (⟪ψ, A ψ⟫_ℂ).re -
        sharpScatteringReplacementError ε S₀ q v.range a l
          (C₁ * finiteFourierScatteringWeightedMoment b S c P l 0)
          (C₂ * finiteFourierScatteringWeightedMoment b S c P l 1) ≤
        (1 - ε) * finiteFourierOccupationExpectation b S c (highMomentumKinetic b.side P) +
        κ * (∫ X, (Interaction.bounded v).pairEnergy b X * ‖configurationFourierPolynomial b S c X‖ ^ 2))
    (w : Jet b) (hw : HasFourierGradient b w) :
    (1 - ε) ^ 2 * a * (⟪w.1, A w.1⟫_ℂ).re -
      sharpScatteringReplacementError ε S₀ q v.range a l
        (C₁ * configurationScatteringWeightedMoment b w.1 P l 0)
        (C₂ * configurationScatteringWeightedMoment b w.1 P l 1) ≤
      (1 - ε) * configurationOccupationExpectation b w.1 (highMomentumKinetic b.side P) +
      κ * (∫ X, (Interaction.bounded v).pairEnergy b X * ‖w.1 X‖ ^ 2) := by
  let c (k : ModeAssignment b.particles) := (configurationFourierBasis b).repr w.1 k
  let ψ (S : Finset (ModeAssignment b.particles)) : ConfigurationL2 b :=
    ∑ k ∈ S, c k • configurationFourierBasis b k
  have hψ : Tendsto ψ atTop (𝓝 w.1) := (configurationFourierBasis b).hasSum_repr w.1
  have hA : Tendsto (fun S ↦ (⟪ψ S, A (ψ S)⟫_ℂ).re) atTop (𝓝 (⟪w.1, A w.1⟫_ℂ).re) :=
    (Complex.continuous_re.comp (continuous_id.inner A.continuous)).continuousAt.tendsto.comp hψ
  have hV : Tendsto (fun S ↦ (⟪ψ S, pairInteractionOperator b (.bounded v) (ψ S)⟫_ℂ).re)
      atTop (𝓝 (⟪w.1, pairInteractionOperator b (.bounded v) w.1⟫_ℂ).re) :=
    (Complex.continuous_re.comp
      (continuous_id.inner (pairInteractionOperator b (.bounded v)).continuous)).continuousAt.tendsto.comp hψ
  have hK := tendsto_finiteFourierOccupationExpectation b w.1 (highMomentumKinetic b.side P)
    (configurationOccupationExpectation_high_summable b w hw P)
  have hG := (tendsto_finiteFourierScatteringWeightedMoment b w hw hP l 0).const_mul C₁
  have hH := (tendsto_finiteFourierScatteringWeightedMoment b w hw hP l 1).const_mul C₂
  have hErr : Continuous (fun t : ℝ × ℝ ↦ sharpScatteringReplacementError ε S₀ q v.range a l t.1 t.2) := by
    unfold sharpScatteringReplacementError
    exact continuous_const.mul ((continuous_const.mul (continuous_const.mul continuous_fst)).add
      (continuous_const.mul (continuous_const.mul continuous_snd)))
  rw [← pairInteractionOperator_inner_re]
  refine le_of_tendsto_of_tendsto ((hA.const_mul ((1 - ε) ^ 2 * a)).sub
    (hErr.continuousAt.tendsto.comp (hG.prodMk_nhds hH)))
    ((hK.const_mul (1 - ε)).add (hV.const_mul κ)) ?_
  refine Eventually.of_forall fun S ↦ ?_
  have hVeq : (⟪ψ S, pairInteractionOperator b (.bounded v) (ψ S)⟫_ℂ).re =
      ∫ X, (Interaction.bounded v).pairEnergy b X * ‖configurationFourierPolynomial b S c X‖ ^ 2 := by
    rw [pairInteractionOperator_inner_re]
    apply integral_congr_ae
    filter_upwards [configurationFourierPolynomial_sum_ae b S c] with X hX
    change ψ S X = _ at hX
    rw [hX]
  change (1 - ε) ^ 2 * a * (⟪ψ S, A (ψ S)⟫_ℂ).re -
    sharpScatteringReplacementError ε S₀ q v.range a l
      (C₁ * finiteFourierScatteringWeightedMoment b S c P l 0)
      (C₂ * finiteFourierScatteringWeightedMoment b S c P l 1) ≤
    (1 - ε) * finiteFourierOccupationExpectation b S c (highMomentumKinetic b.side P) +
      κ * (⟪ψ S, pairInteractionOperator b (.bounded v) (ψ S)⟫_ℂ).re
  rw [hVeq]
  exact hPoly S c

end
end BoseEinstein
