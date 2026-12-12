import BoseEinstein.ScatteringTrialListDeletion
import BoseEinstein.SmoothCutoff
import BoseEinstein.BoundedRealMultiplication
import BoseEinstein.FormHilbert

/-!
# The periodic Jastrow multiplier on physical particle sectors

An even smooth periodic pair profile defines a bosonic contraction. A
strict hard-core margin places its product with each occupation wave in
the physical form domain.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- A smooth periodic pair profile for the Jastrow product. -/
structure ScatteringTrialProfile (L : SideLength) where
  value : Torus L → ℝ
  even : ∀ x, value (-x) = value x
  range : ∀ x, value x ∈ Icc (0 : ℝ) 1
  smooth : ContDiff ℝ smoothOrder
    (fun x : Fin 3 → ℝ ↦ value (fun j ↦ (x j : AddCircle L.val)))

variable {L : SideLength} (f : ScatteringTrialProfile L)

/-- For a hard core the pair profile vanishes on a strict enlargement of
the forbidden ball. -/
def ScatteringTrialProfile.admissible (v : Interaction) : Prop :=
  match v with
  | .bounded _ => True
  | .hardSphere a => ∃ r > a.val, ∀ x, torusDistance L x 0 ≤ r → f.value x = 0

/-- The physical torus Jastrow product. -/
def ScatteringTrialProfile.factor (n : ℕ) (X : Configuration ⟨n, L⟩) : ℝ :=
  scatteringTrialFactor f.value X

theorem ScatteringTrialProfile.factor_mem_Icc (n : ℕ) (X : Configuration ⟨n, L⟩) :
    f.factor n X ∈ Icc (0 : ℝ) 1 :=
  scatteringTrialDeletedFactor_mem_Icc f.range X ∅

private theorem factor_relabel (n : ℕ) (σ : Equiv.Perm (Fin n)) (X : Configuration ⟨n, L⟩) :
    f.factor n (relabelConfiguration ⟨n, L⟩ σ X) = f.factor n X := by
  have h : (Finset.univ.image σ.toEmbedding : Finset (Fin n)) = Finset.univ := by
    ext i
    exact iff_of_true (Finset.mem_image.mpr ⟨σ.symm i, Finset.mem_univ _, σ.apply_symm_apply i⟩)
      (Finset.mem_univ _)
  have hRelabel : relabelConfiguration ⟨n, L⟩ σ X = X ∘ σ.toEmbedding :=
    funext (relabelConfiguration_apply ⟨n, L⟩ σ X)
  rw [hRelabel, ScatteringTrialProfile.factor, scatteringTrialFactor_comp_embedding_eq_deletedFactor f.even,
    h, Finset.compl_univ]
  rfl

theorem ScatteringTrialProfile.factor_contDiff (n : ℕ) :
    ContDiff ℝ smoothOrder (fun X : LiftedConfiguration ⟨n, L⟩ ↦
      (f.factor n (projectConfiguration ⟨n, L⟩ X) : ℂ)) := by
  have hReal : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration ⟨n, L⟩ ↦
      f.factor n (projectConfiguration ⟨n, L⟩ X)) := by
    unfold ScatteringTrialProfile.factor scatteringTrialFactor scatteringTrialDeletedFactor
    apply contDiff_prod
    intro p _
    have hProj (i : Fin n) : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration ⟨n, L⟩ ↦ X i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin 3 → ℝ) i).contDiff
    let G (X : LiftedConfiguration ⟨n, L⟩) :=
      f.value (fun j ↦ ((X p.1 j - X p.2 j : ℝ) : AddCircle L.val))
    have hG : ContDiff ℝ smoothOrder G := f.smooth.comp ((hProj p.1).sub (hProj p.2))
    convert hG using 1
    funext X
    congr 1
  exact Complex.ofRealCLM.contDiff.comp hReal

private theorem torusDistance_sub_zero (x y : Torus L) :
    torusDistance L (x - y) 0 = torusDistance L x y := by
  unfold torusDistance
  simp only [Pi.sub_apply, Pi.zero_apply, dist_eq_norm, sub_zero]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem continuous_configuration_pairDistance (b : Box) (i j : Fin b.particles) :
    Continuous (fun X : Configuration b ↦ torusDistance b.side (X i) (X j)) := by
  let P (X : Configuration b) : Torus b.side × Torus b.side := (X i, X j)
  let d (z : Torus b.side × Torus b.side) := torusDistance b.side z.1 z.2
  have hpair : Continuous (fun X : Configuration b ↦ (X i, X j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  change Continuous (d ∘ P)
  exact (continuous_torusDistance b.side : Continuous d).comp (hpair : Continuous P)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem ScatteringTrialProfile.factor_support_allowed (n : ℕ) (v : Interaction) (hf : f.admissible v) :
    tsupport (fun X ↦ (f.factor n X : ℂ)) ⊆ v.allowed ⟨n, L⟩ := by
  cases v with
  | bounded w => exact subset_univ _
  | hardSphere a =>
    obtain ⟨r, ha, hr⟩ := hf
    let K := {X : Configuration ⟨n, L⟩ | ∀ i j : Fin n, i < j →
      r ≤ torusDistance L (X i) (X j)}
    have hK : IsClosed K := by
      have hInter : K = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j,
          {X : Configuration ⟨n, L⟩ | r ≤ torusDistance L (X i) (X j)} := by
        ext X
        simp [K]
      rw [hInter]
      refine isClosed_iInter (fun i ↦ isClosed_iInter (fun j ↦ isClosed_iInter (fun _ ↦ ?_)))
      exact isClosed_le continuous_const (continuous_configuration_pairDistance ⟨n, L⟩ i j)
    have hSupp : Function.support (fun X ↦ (f.factor n X : ℂ)) ⊆ K := by
      intro X hX
      change ∀ i j : Fin n, i < j → r ≤ torusDistance L (X i) (X j)
      intro i j hij
      apply le_of_not_gt
      intro hClose
      have hz := scatteringTrialFactor_eq_zero_of_pair f.range f.even X hij.ne.symm
        (hr (X i - X j) ((torusDistance_sub_zero (X i) (X j)).symm ▸ hClose.le))
      exact hX (Complex.ofReal_eq_zero.mpr hz)
    have hClosure : tsupport (fun X ↦ (f.factor n X : ℂ)) ⊆ K := closure_minimal hSupp hK
    apply hClosure.trans
    intro X hX
    exact (mem_hardSphereDomain ⟨n, L⟩ a.val X).2
      (fun i j hij ↦ ha.trans_le (hX i j hij))

private theorem factor_memLp (n : ℕ) :
    MemLp (fun X ↦ (f.factor n X : ℂ)) ∞ (volume : Measure (Configuration ⟨n, L⟩)) := by
  have h := (f.factor_contDiff n).continuous.measurable.comp (measurable_liftConfiguration ⟨n, L⟩)
  simp only [Function.comp_def, project_liftConfiguration] at h
  apply memLp_top_of_bound h.aestronglyMeasurable 1
  exact Eventually.of_forall fun X ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (f.factor_mem_Icc n X).1]
    exact (f.factor_mem_Icc n X).2

private theorem factor_mul_bosonic (n : ℕ) (ψ : ConfigurationL2 ⟨n, L⟩)
    (hψ : IsBosonic ⟨n, L⟩ ψ) :
    IsBosonic ⟨n, L⟩ (boundedRealMultiplication (f.factor n) (factor_memLp f n) ψ) := by
  intro σ
  let P := relabelConfiguration ⟨n, L⟩ σ
  let F := boundedRealMultiplication (f.factor n) (factor_memLp f n) ψ
  have hF := boundedRealMultiplication_ae (f.factor n) (factor_memLp f n) ψ
  have hP := (measurePreserving_relabelConfiguration ⟨n, L⟩ σ).quasiMeasurePreserving.ae hF
  filter_upwards [hF, hP, hψ σ] with X hX hPX hψX
  have hEq : (fun i ↦ X (σ i)) = P X := funext fun i ↦ (relabelConfiguration_apply ⟨n, L⟩ σ X i).symm
  change F (fun i ↦ X (σ i)) = F X
  change ψ (fun i ↦ X (σ i)) = ψ X at hψX
  rw [hEq] at hψX ⊢
  change F (P X) = (f.factor n (P X) : ℂ) * ψ (P X) at hPX
  rw [hPX, hX, hψX, factor_relabel]

/-- Multiplication by the real Jastrow product within one bosonic sector. -/
def ScatteringTrialProfile.multiplier (n : ℕ) :
    BosonicL2 ⟨n, L⟩ →L[ℂ] BosonicL2 ⟨n, L⟩ :=
  ((boundedRealMultiplication (f.factor n) (factor_memLp f n)).comp
    (bosonicSubmodule ⟨n, L⟩).subtypeL).codRestrict _ (fun ψ ↦
      (mem_bosonicSubmodule ⟨n, L⟩ _).2 (factor_mul_bosonic f n ψ.val
        ((mem_bosonicSubmodule ⟨n, L⟩ _).1 ψ.property)))

theorem ScatteringTrialProfile.multiplier_ae (n : ℕ) (ψ : BosonicL2 ⟨n, L⟩) :
    (f.multiplier n ψ).val =ᵐ[volume] fun X ↦ (f.factor n X : ℂ) * ψ.val X :=
  boundedRealMultiplication_ae _ _ _

theorem ScatteringTrialProfile.multiplier_norm_le (n : ℕ) : ‖f.multiplier n‖ ≤ 1 := by
  have h := norm_boundedRealMultiplication_le (f.factor n) (factor_memLp f n) zero_le_one
    (Eventually.of_forall fun X ↦ by
      rw [abs_of_nonneg (f.factor_mem_Icc n X).1]
      exact (f.factor_mem_Icc n X).2)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro ψ
  change ‖boundedRealMultiplication (f.factor n) (factor_memLp f n) ψ.val‖ ≤ 1 * ‖ψ.val‖
  exact ((boundedRealMultiplication _ _).le_opNorm ψ.val).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

local instance (n : ℕ) : CompleteSpace (BosonicL2 ⟨n, L⟩) :=
  (isClosed_bosonicSubmodule ⟨n, L⟩).isComplete.completeSpace_coe

theorem ScatteringTrialProfile.multiplier_adjoint (n : ℕ) :
    (f.multiplier n).adjoint = f.multiplier n := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [(f.multiplier n).adjoint_inner_right]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_boundedRealMultiplication (f.factor n) (factor_memLp f n))) x.val y.val

/-- The norm of a filtered wave is its squared Jastrow factor integrated
against the physical configuration law of that wave. -/
theorem ScatteringTrialProfile.multiplier_norm_sq (n : ℕ) (ψ : BosonicL2 ⟨n, L⟩) :
    ‖f.multiplier n ψ‖ ^ 2 = ∫ X, f.factor n X ^ 2 * ‖ψ.val X‖ ^ 2 :=
  norm_sq_boundedRealMultiplication_eq_integral _ _ _

end
end BoseEinstein
