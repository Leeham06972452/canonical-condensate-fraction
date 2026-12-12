import BoseEinstein.PeriodicDerivative

/-!
# Fourier coefficients of the gradient

Integration by parts against the labelled waves identifies the derivative
coefficients of the smooth tests. The identities pass to the closed form
domain and determine its weak gradient uniquely from the wavefunction.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

theorem contDiff_configurationWave_lift (b : Box) (k : ModeAssignment b.particles) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun X : LiftedConfiguration b ↦ configurationWave b k (projectConfiguration b X)) := by
  simp_rw [configurationWave_projectConfiguration]
  exact contDiff_const.mul (Complex.contDiff_exp.comp (liftedFourierPhase b k).contDiff)

private theorem coordinateDerivative_mul (b : Box) {f g : Configuration b → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : LiftedConfiguration b ↦ f (projectConfiguration b Y)))
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : LiftedConfiguration b ↦ g (projectConfiguration b Y)))
    (p : Direction b) (X : Configuration b) :
    coordinateDerivative b (fun Z ↦ f Z * g Z) p X =
      f X * coordinateDerivative b g p X + g X * coordinateDerivative b f p X := by
  unfold coordinateDerivative
  rw [fderiv_fun_mul (hf.differentiable (by simp)).differentiableAt
    (hg.differentiable (by simp)).differentiableAt]
  simp only [add_apply, smul_apply, smul_eq_mul, project_liftConfiguration]

private theorem coordinateDerivative_conj (b : Box) {f : Configuration b → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : LiftedConfiguration b ↦ f (projectConfiguration b Y)))
    (p : Direction b) (X : Configuration b) :
    coordinateDerivative b (fun Z ↦ conj (f Z)) p X = conj (coordinateDerivative b f p X) := by
  let C := Complex.conjCLE.toContinuousLinearMap
  have hd := C.hasFDerivAt.comp (liftConfiguration b X)
    ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt)
  unfold coordinateDerivative
  change fderiv ℝ (C ∘ (fun Y : LiftedConfiguration b ↦ f (projectConfiguration b Y)))
    (liftConfiguration b X) _ = _
  rw [hd.fderiv]
  rfl

theorem repr_configurationFourierBasis_toLp (b : Box) (k : ModeAssignment b.particles)
    {f : Configuration b → ℂ} (hf : MemLp f 2 (volume : Measure (Configuration b))) :
    (configurationFourierBasis b).repr (hf.toLp f) k =
      ∫ X, conj (configurationWave b k X) * f X ∂(volume : Measure (Configuration b)) := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [configurationFourierBasis_ae_eq b k, hf.coeFn_toLp] with X hX hFX
  rw [RCLike.inner_apply, hX, hFX, mul_comm]

private theorem conj_kineticFactor (b : Box) (k : ModeAssignment b.particles) (p : Direction b) :
    conj (kineticFactor b k p) = -kineticFactor b k p := by
  simp only [kineticFactor, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

theorem SmoothTest.repr_jet_derivative {b : Box} {v : Interaction} (f : SmoothTest b v)
    (p : Direction b) (k : ModeAssignment b.particles) :
    (configurationFourierBasis b).repr (f.jet.2 p) k =
      kineticFactor b k p * (configurationFourierBasis b).repr f.jet.1 k := by
  let w := configurationWave b k
  let G (X : Configuration b) := conj (w X) * f.toFun X
  let H (X : Configuration b) := conj (w X) * coordinateDerivative b f.toFun p X
  have hw := contDiff_configurationWave_lift b k
  have hwc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun X : LiftedConfiguration b ↦ conj (w (projectConfiguration b X))) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hw
  have hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun X : LiftedConfiguration b ↦ G (projectConfiguration b X)) :=
    hwc.mul f.smooth
  have hprod (X : Configuration b) : coordinateDerivative b G p X = H X - kineticFactor b k p * G X := by
    rw [coordinateDerivative_mul b hwc f.smooth, coordinateDerivative_conj b hw,
      coordinateDerivative_configurationWave, map_mul, conj_kineticFactor]
    dsimp only [H, G, w]
    ring
  have hkin := (integrable_of_contDiff_lift b hG).const_mul (kineticFactor b k p)
  have hH : Integrable H (volume : Measure (Configuration b)) := by
    refine ((integrable_coordinateDerivative b hG p).add hkin).congr ?_
    exact Filter.Eventually.of_forall fun X ↦ by simp only [Pi.add_apply, hprod, sub_add_cancel]
  have heq := integral_coordinateDerivative_eq_zero b hG p
  simp_rw [hprod] at heq
  rw [integral_sub hH hkin, integral_const_mul] at heq
  unfold SmoothTest.jet
  rw [repr_configurationFourierBasis_toLp, repr_configurationFourierBasis_toLp]
  exact sub_eq_zero.mp heq

/-- The Fourier multiplier relations for the partial derivatives of a jet. -/
def HasFourierGradient (b : Box) (u : Jet b) : Prop :=
  ∀ p k, (configurationFourierBasis b).repr (u.2 p) k =
    kineticFactor b k p * (configurationFourierBasis b).repr u.1 k

theorem isClosed_hasFourierGradient (b : Box) : IsClosed {u : Jet b | HasFourierGradient b u} := by
  simp only [HasFourierGradient, Set.ofPred_forall]
  refine isClosed_iInter (fun p ↦ isClosed_iInter fun k ↦ isClosed_eq ?_ ?_)
  · simp only [HilbertBasis.repr_apply_apply]
    exact continuous_const.inner ((continuous_apply p).comp continuous_snd)
  · simp only [HilbertBasis.repr_apply_apply]
    exact continuous_const.mul (continuous_const.inner continuous_fst)

theorem hasFourierGradient_of_mem_formDomain (b : Box) (v : Interaction) {u : Jet b}
    (hu : u ∈ formDomain b v) : HasFourierGradient b u := by
  refine closure_minimal ?_ (isClosed_hasFourierGradient b) hu.1
  rintro _ ⟨f, rfl⟩
  exact f.repr_jet_derivative

theorem formDomain_eq_of_fst_eq (b : Box) (v : Interaction) {u w : Jet b}
    (hu : u ∈ formDomain b v) (hw : w ∈ formDomain b v) (heq : u.1 = w.1) : u = w := by
  refine Prod.ext heq (funext fun p ↦ (configurationFourierBasis b).repr.injective (lp.ext (funext fun k ↦ ?_)))
  rw [hasFourierGradient_of_mem_formDomain b v hu p k, hasFourierGradient_of_mem_formDomain b v hw p k, heq]

theorem HasFourierGradient.kineticEnergy_hasSum {b : Box} {u : Jet b} (hu : HasFourierGradient b u) :
    HasSum (fun k ↦ occupationKineticEnergy b.side (assignmentOccupation k) *
      ‖(configurationFourierBasis b).repr u.1 k‖ ^ 2) (∑ p, ‖u.2 p‖ ^ 2) := by
  have hs (p : Direction b) : HasSum (fun k ↦ ‖(configurationFourierBasis b).repr (u.2 p) k‖ ^ 2) (‖u.2 p‖ ^ 2) := by
    simpa [Real.rpow_two] using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      ((configurationFourierBasis b).repr (u.2 p))
  convert (hasSum_sum (s := Finset.univ) (fun p _ ↦ hs p)) using 1
  funext k
  have hkin : (∑ p : Direction b, ‖kineticFactor b k p‖ ^ 2) =
      occupationKineticEnergy b.side (assignmentOccupation k) := by
    simpa only [norm_smul, (configurationFourierBasis b).orthonormal.norm_eq_one k, mul_one]
      using configurationFourierBasis_kineticEnergy b k
  rw [← hkin, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [hu p k, norm_mul, mul_pow]

end
end BoseEinstein
