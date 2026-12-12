import BoseEinstein.ScatteringTrialOccupationKinetic
import BoseEinstein.LocalStateTranslationMeasure
import BoseEinstein.InteractionEnergy

/-!
# Physical Jastrow kinetic identity in an occupation sector

The difference between the filtered kinetic energy and the reference
kinetic pairing is the squared gradient of the real multiplier times the
unfiltered position density. The polarized occupation identity evaluates
the reference term at the original free eigenvalue.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ComplexConjugate InnerProductSpace
open private occupationRepresentative occupationRepresentative_contDiff occupationWave_ae_representative
  filteredOccupationTest from BoseEinstein.ScatteringTrialPhysicalForms
open private memLp_comp_configurationLift from BoseEinstein.SmoothCutoff

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The Cartesian partial derivative of the real periodic Jastrow product. -/
def ScatteringTrialProfile.factorPartial {L : SideLength} (f : ScatteringTrialProfile L) (n : ℕ)
    (p : Direction ⟨n, L⟩) (X : Configuration ⟨n, L⟩) : ℝ :=
  fderiv ℝ (fun Y : LiftedConfiguration ⟨n, L⟩ ↦ f.factor n (projectConfiguration ⟨n, L⟩ Y))
    (liftConfiguration ⟨n, L⟩ X) (Pi.single p.1 (Pi.single p.2 1))

/-- The squared gradient of the real periodic Jastrow product. -/
def ScatteringTrialProfile.gradientCost {L : SideLength} (f : ScatteringTrialProfile L) (n : ℕ)
    (X : Configuration ⟨n, L⟩) : ℝ :=
  ∑ p : Direction ⟨n, L⟩, f.factorPartial n p X ^ 2

theorem ScatteringTrialProfile.factor_contDiff_real {L : SideLength} (f : ScatteringTrialProfile L) (n : ℕ) :
    ContDiff ℝ smoothOrder (fun X : LiftedConfiguration ⟨n, L⟩ ↦ f.factor n (projectConfiguration ⟨n, L⟩ X)) := by
  have h := Complex.reCLM.contDiff.comp (f.factor_contDiff n)
  have hEq : (Complex.reCLM ∘ fun Y : LiftedConfiguration ⟨n, L⟩ ↦ (f.factor n (projectConfiguration ⟨n, L⟩ Y) : ℂ)) =
      (fun Y ↦ f.factor n (projectConfiguration ⟨n, L⟩ Y)) := by
    funext Y
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re]
  rw [hEq] at h
  exact h

theorem ScatteringTrialProfile.measurable_gradientCost {L : SideLength} (f : ScatteringTrialProfile L) (n : ℕ) :
    Measurable (f.gradientCost n) := by
  apply Finset.measurable_sum
  intro p _
  have hC : Continuous (fun Y : LiftedConfiguration ⟨n, L⟩ ↦
      fderiv ℝ (fun Z : LiftedConfiguration ⟨n, L⟩ ↦ f.factor n (projectConfiguration ⟨n, L⟩ Z)) Y
        (Pi.single p.1 (Pi.single p.2 1))) :=
    ((f.factor_contDiff_real n).continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hC.measurable.comp (measurable_liftConfiguration ⟨n, L⟩)).pow_const 2

private def squaredFilteredOccupationTest {L : SideLength} (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (n : ℕ) (a : Occupation n) : SmoothTest ⟨n, L⟩ v := by
  let b : Box := ⟨n, L⟩
  let F (X : Configuration b) := (f.factor n X : ℂ) ^ 2 * occupationRepresentative b a X
  refine SmoothTest.ofContDiff b v F (((f.factor_contDiff n).pow 2).mul (occupationRepresentative_contDiff b a)) ?_
  refine (closure_mono ?_).trans (f.factor_support_allowed n v hf)
  intro X hX hZero
  exact hX (by simp [F, show (f.factor n X : ℂ) = 0 from hZero])

private theorem coordinateDerivative_occupationRepresentative_memLp (b : Box) (a : Occupation b.particles)
    (p : Direction b) : MemLp (coordinateDerivative b (occupationRepresentative b a) p) 2
      (volume : Measure (Configuration b)) :=
  memLp_comp_configurationLift b (((occupationRepresentative_contDiff b a).continuous_fderiv (by simp)).clm_apply
    continuous_const) 2

private theorem integrable_conj_mul_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ conj (f x) * g x) μ := by
  have hc : MemLp (fun x ↦ conj (f x)) 2 μ :=
    hf.mono (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ (Complex.norm_conj _).le)
  exact hc.integrable_mul hg

private theorem realMultiplier_directional_ims {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → ℝ) (ψ : E → ℂ) (x u : E)
    (hG : DifferentiableAt ℝ G x) (hψ : DifferentiableAt ℝ ψ x) :
    ‖fderiv ℝ (fun y ↦ G y • ψ y) x u‖ ^ 2 -
      ⟪fderiv ℝ ψ x u, fderiv ℝ (fun y ↦ (G y * G y) • ψ y) x u⟫_ℝ =
      (fderiv ℝ G x u) ^ 2 * ‖ψ x‖ ^ 2 := by
  change ‖fderiv ℝ (G • ψ) x u‖ ^ 2 -
      ⟪fderiv ℝ ψ x u, fderiv ℝ ((G * G) • ψ) x u⟫_ℝ = _
  rw [(hG.hasFDerivAt.smul hψ.hasFDerivAt).fderiv,
    ((hG.hasFDerivAt.mul hG.hasFDerivAt).smul hψ.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.mul_apply, smul_eq_mul,
    norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- The exact unscaled kinetic identity for a Jastrow-filtered occupation
wave. Multiplication by the kinetic constant can be added afterwards. -/
theorem ScatteringTrialProfile.occupationForm_kinetic_eq {L : SideLength}
    (f : ScatteringTrialProfile L) (v : Interaction) (hf : f.admissible v) (n : ℕ) (a : Occupation n) :
    let b : Box := ⟨n, L⟩
    let u := f.occupationForm v hf n a
    (∑ p : Direction b, ‖(hilbertJetEquiv b u.val).2 p‖ ^ 2) =
      occupationKineticEnergy L a * ‖formEmbedding b v u‖ ^ 2 +
        ∫ X, f.gradientCost n X * ‖occupationWave b a X‖ ^ 2 := by
  let b : Box := ⟨n, L⟩
  let ψ := occupationRepresentative b a
  let φ := filteredOccupationTest f v hf n a
  let η := squaredFilteredOccupationTest f v hf n a
  let dψ := coordinateDerivative b ψ
  let dφ := coordinateDerivative b φ.toFun
  let dη := coordinateDerivative b η.toFun
  have hPoint (p : Direction b) (X : Configuration b) :
      ‖dφ p X‖ ^ 2 - (conj (dψ p X) * dη p X).re = f.factorPartial n p X ^ 2 * ‖ψ X‖ ^ 2 := by
    let Y := liftConfiguration b X
    let e : LiftedConfiguration b := Pi.single p.1 (Pi.single p.2 1)
    let G (Z : LiftedConfiguration b) := f.factor n (projectConfiguration b Z)
    let P (Z : LiftedConfiguration b) := ψ (projectConfiguration b Z)
    have hG : DifferentiableAt ℝ G Y := ((f.factor_contDiff_real n).differentiable (by simp)) Y
    have hP : DifferentiableAt ℝ P Y := ((occupationRepresentative_contDiff b a).differentiable (by simp)) Y
    have h := realMultiplier_directional_ims G P Y e hG hP
    rw [real_inner_eq_re_inner (𝕜 := ℂ), RCLike.inner_apply'] at h
    have hPhi : (fun Z : LiftedConfiguration b ↦ G Z • P Z) = fun Z ↦ φ.toFun (projectConfiguration b Z) := by
      funext Z
      exact Complex.real_smul
    have hEta : (fun Z : LiftedConfiguration b ↦ (G Z * G Z) • P Z) = fun Z ↦ η.toFun (projectConfiguration b Z) := by
      funext Z
      simp only [Complex.real_smul, Complex.ofReal_mul, pow_two, G, P, ψ, η, squaredFilteredOccupationTest, SmoothTest.ofContDiff]
      rfl
    rw [hPhi, hEta] at h
    change _ = f.factorPartial n p X ^ 2 * ‖ψ (projectConfiguration b Y)‖ ^ 2 at h
    rw [show projectConfiguration b Y = X from project_liftConfiguration b X] at h
    exact h
  have hW (p : Direction b) : Integrable (fun X ↦ conj (dψ p X) * dη p X) :=
    integrable_conj_mul_of_memLp (coordinateDerivative_occupationRepresentative_memLp b a p) (η.partial_memLp p)
  have hK (p : Direction b) : Integrable (fun X ↦ ‖dφ p X‖ ^ 2) :=
    (φ.partial_memLp p).integrable_norm_pow (by norm_num)
  have hC (p : Direction b) : Integrable (fun X ↦ f.factorPartial n p X ^ 2 * ‖ψ X‖ ^ 2) :=
    ((hK p).sub (hW p).re).congr (Eventually.of_forall (hPoint p))
  have hIntegral (p : Direction b) :
      ‖φ.jet.2 p‖ ^ 2 = (∫ X, conj (dψ p X) * dη p X).re +
        ∫ X, f.factorPartial n p X ^ 2 * ‖ψ X‖ ^ 2 := by
    have hRe : (∫ X, (conj (dψ p X) * dη p X).re) = (∫ X, conj (dψ p X) * dη p X).re := integral_re (hW p)
    have hAdd : (∫ X, (conj (dψ p X) * dη p X).re + f.factorPartial n p X ^ 2 * ‖ψ X‖ ^ 2) =
      (∫ X, (conj (dψ p X) * dη p X).re) + ∫ X, f.factorPartial n p X ^ 2 * ‖ψ X‖ ^ 2 :=
      integral_add (hW p).re (hC p)
    rw [← integral_lp_norm_sq, ← hRe, ← hAdd]
    apply integral_congr_ae
    filter_upwards [(φ.partial_memLp p).coeFn_toLp] with X hEq
    change ‖φ.jet.2 p X‖ ^ 2 = _
    rw [show φ.jet.2 p X = dφ p X from hEq]
    linarith only [hPoint p X]
  have hψLp : MemLp ψ 2 (volume : Measure (Configuration b)) :=
    (Lp.memLp (occupationWave b a)).ae_eq (occupationWave_ae_representative b a)
  have hOverlap : (∫ X, conj (ψ X) * η.toFun X).re = ‖φ.jet.1‖ ^ 2 := by
    have hRe : (∫ X, (conj (ψ X) * η.toFun X).re) = (∫ X, conj (ψ X) * η.toFun X).re :=
      integral_re (integrable_conj_mul_of_memLp hψLp η.memLp)
    rw [← hRe, ← integral_lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [φ.memLp.coeFn_toLp] with X hX
    rw [show φ.jet.1 X = φ.toFun X from hX]
    change (conj (ψ X) * ((f.factor n X : ℂ) ^ 2 * ψ X)).re = ‖(f.factor n X : ℂ) * ψ X‖ ^ 2
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_cast
  have hBase : (∑ p : Direction b, (∫ X, conj (dψ p X) * dη p X).re) =
      occupationKineticEnergy L a * ‖φ.jet.1‖ ^ 2 := by
    rw [← Complex.re_sum]
    have h := congrArg Complex.re (scatteringTrial_occupationKineticPairing b v a η)
    change (∑ p : Direction b, ∫ X, conj (dψ p X) * dη p X).re =
      ((occupationKineticEnergy L a : ℂ) * ∫ X, conj (ψ X) * η.toFun X).re at h
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hOverlap] at h
    exact h
  intro b' u
  have hJet : hilbertJetEquiv b u.val = φ.jet := (hilbertJetEquiv b).apply_symm_apply φ.jet
  change (∑ p : Direction b, ‖(hilbertJetEquiv b u.val).2 p‖ ^ 2) =
    occupationKineticEnergy L a * ‖(formEmbedding b v u).val‖ ^ 2 +
      ∫ X, f.gradientCost n X * ‖occupationWave b a X‖ ^ 2
  rw [formEmbedding_val, hJet]
  simp_rw [hIntegral]
  rw [Finset.sum_add_distrib, hBase]
  congr 1
  rw [← integral_finsetSum _ (fun p _ ↦ hC p)]
  apply integral_congr_ae
  filter_upwards [occupationWave_ae_representative b a] with X hX
  change (∑ p, f.factorPartial n p X ^ 2 * ‖ψ X‖ ^ 2) = f.gradientCost n X * ‖occupationWave b a X‖ ^ 2
  rw [← Finset.sum_mul, show occupationWave b a X = ψ X from hX]
  rfl

end
end BoseEinstein
