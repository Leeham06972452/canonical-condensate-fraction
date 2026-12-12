import BoseEinstein.FormCompact
import BoseEinstein.OperatorDomain
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The hard-sphere Dirichlet resolvent

The inclusion of the closed gradient domain into the allowed bosonic
Hilbert space gives the resolvent by the adjoint of the form embedding.
The weak equation is the variational equation for the Dirichlet Laplacian
shifted by one.
-/

namespace BoseEinstein

open scoped InnerProductSpace LinearPMap

noncomputable section

set_option maxHeartbeats 700000

variable (b : Box) (a : {a : ℝ // 0 < a})

private theorem formEmbedding_mem_hardSphere (u : hilbertFormDomain b (.hardSphere a)) :
    formEmbedding b (.hardSphere a) u ∈ hardSphereSubmodule b a.val := by
  obtain ⟨ψ, hψ⟩ := formDomain_supported_hardSphere b a (hilbertJetEquiv b u.val)
    ((mem_hilbertFormDomain b (.hardSphere a) u.val).1 u.property)
  have heq : ψ.val = formEmbedding b (.hardSphere a) u := Subtype.ext hψ
  rw [← heq]
  exact ψ.property

def hardSphereFormEmbedding : hilbertFormDomain b (.hardSphere a) →L[ℂ] HardSphereL2 b a.val :=
  (formEmbedding b (.hardSphere a)).codRestrict _ (formEmbedding_mem_hardSphere b a)

@[simp] theorem hardSphereFormEmbedding_val (u : hilbertFormDomain b (.hardSphere a)) :
    (hardSphereFormEmbedding b a u).val = formEmbedding b (.hardSphere a) u := rfl

theorem hardSphereFormEmbedding_injective : Function.Injective (hardSphereFormEmbedding b a) := by
  intro u w huw
  exact formEmbedding_injective b (.hardSphere a) (congrArg Subtype.val huw)

theorem norm_hardSphereFormEmbedding_le_one : ‖hardSphereFormEmbedding b a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖(hilbertJetEquiv b u.val).1‖ ^ 2 ≤ ‖u.val‖ ^ 2
  rw [hilbertJet_norm_sq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))

theorem isCompactOperator_hardSphereFormEmbedding : IsCompactOperator (hardSphereFormEmbedding b a) :=
  (isCompactOperator_formEmbedding b (.hardSphere a)).codRestrict
    (formEmbedding_mem_hardSphere b a) (isClosed_hardSphereSubmodule b a.val)

/-- The variational inverse of the Dirichlet Hamiltonian plus the identity. -/
def hardSphereResolvent : HardSphereL2 b a.val →L[ℂ] HardSphereL2 b a.val :=
  (hardSphereFormEmbedding b a).comp (hardSphereFormEmbedding b a).adjoint

theorem isCompactOperator_hardSphereResolvent : IsCompactOperator (hardSphereResolvent b a) :=
  (isCompactOperator_hardSphereFormEmbedding b a).comp_clm _

theorem isPositive_hardSphereResolvent : (hardSphereResolvent b a).IsPositive := by
  simpa only [hardSphereResolvent, ContinuousLinearMap.adjoint_adjoint] using
    (hardSphereFormEmbedding b a).adjoint.isPositive_adjoint_comp_self

theorem isSelfAdjoint_hardSphereResolvent : IsSelfAdjoint (hardSphereResolvent b a) :=
  (isPositive_hardSphereResolvent b a).isSelfAdjoint

theorem norm_hardSphereResolvent_le_one : ‖hardSphereResolvent b a‖ ≤ 1 := by
  let J := hardSphereFormEmbedding b a
  calc
    _ ≤ ‖J‖ * ‖J.adjoint‖ := J.opNorm_comp_le J.adjoint
    _ = ‖J‖ * ‖J‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ 1 := by
      calc
        ‖J‖ * ‖J‖ ≤ 1 * 1 :=
          mul_le_mul (norm_hardSphereFormEmbedding_le_one b a) (norm_hardSphereFormEmbedding_le_one b a)
            (norm_nonneg J) zero_le_one
        _ = 1 := one_mul _

/-- The form lift of the resolvent satisfies the weak equation against every
test in the closed form domain. -/
theorem hardSphereResolvent_weak_eq (f : HardSphereL2 b a.val)
    (w : hilbertFormDomain b (.hardSphere a)) :
    let u := hilbertJetEquiv b ((hardSphereFormEmbedding b a).adjoint f).val
    let z := hilbertJetEquiv b w.val
    ⟪u.1, z.1⟫_ℂ + ∑ p : Direction b, ⟪u.2 p, z.2 p⟫_ℂ = ⟪f, hardSphereFormEmbedding b a w⟫_ℂ :=
  by
    dsimp only
    rw [← hilbertJet_inner]
    exact (hardSphereFormEmbedding b a).adjoint_inner_left w f

theorem hardSphereResolvent_injective (hd : DenseRange (hardSphereFormEmbedding b a)) :
    Function.Injective (hardSphereResolvent b a) := by
  let J := hardSphereFormEmbedding b a
  refine (hardSphereFormEmbedding_injective b a).comp ?_
  intro f g hfg
  apply ext_inner_right ℂ
  intro y
  exact hd.induction_on y (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)) fun u ↦
      (J.adjoint_inner_left u f).symm.trans (hfg ▸ J.adjoint_inner_left u g)

theorem denseRange_hardSphereResolvent (hd : DenseRange (hardSphereFormEmbedding b a)) :
    DenseRange (hardSphereResolvent b a) := by
  let R := hardSphereResolvent b a
  have hker : R.ker = ⊥ := LinearMap.ker_eq_bot.2 (hardSphereResolvent_injective b a hd)
  have hadj : R.adjoint = R := (isSelfAdjoint_hardSphereResolvent b a).star_eq
  have hclosure : R.range.topologicalClosure = ⊤ := calc
    _ = R.adjoint.range.topologicalClosure := congrArg (fun A : HardSphereL2 b a.val →L[ℂ] HardSphereL2 b a.val ↦
      A.range.topologicalClosure) hadj.symm
    _ = R.kerᗮ := R.orthogonal_ker.symm
    _ = ⊤ := congrArg Submodule.orthogonal hker |>.trans Submodule.bot_orthogonal_eq_top
  exact dense_iff_closure_eq.2 (congrArg (fun K : Submodule ℂ (HardSphereL2 b a.val) ↦
    (K : Set (HardSphereL2 b a.val))) hclosure)

/-- The operator associated with the Dirichlet form by its shifted inverse. -/
def hardSphereHamiltonian (hd : DenseRange (hardSphereFormEmbedding b a)) :
    HardSphereL2 b a.val →ₗ.[ℂ] HardSphereL2 b a.val where
  domain := (hardSphereResolvent b a).toLinearMap.range
  toFun := (LinearEquiv.ofInjective (hardSphereResolvent b a).toLinearMap
    (hardSphereResolvent_injective b a hd)).symm.toLinearMap -
      (hardSphereResolvent b a).toLinearMap.range.subtype

theorem shiftedHardSphereHamiltonian_resolvent (hd : DenseRange (hardSphereFormEmbedding b a))
    (f : HardSphereL2 b a.val) :
    hardSphereHamiltonian b a hd ⟨hardSphereResolvent b a f, ⟨f, rfl⟩⟩ +
      hardSphereResolvent b a f = f := by
  change (LinearEquiv.ofInjective (hardSphereResolvent b a).toLinearMap
    (hardSphereResolvent_injective b a hd)).symm
      ((LinearEquiv.ofInjective (hardSphereResolvent b a).toLinearMap
        (hardSphereResolvent_injective b a hd)) f) - hardSphereResolvent b a f +
          hardSphereResolvent b a f = f
  rw [LinearEquiv.symm_apply_apply, sub_add_cancel]

theorem isSelfAdjoint_hardSphereHamiltonian (hd : DenseRange (hardSphereFormEmbedding b a)) :
    IsSelfAdjoint (hardSphereHamiltonian b a hd) := by
  refine isSelfAdjoint_of_shift_surjective (A := hardSphereHamiltonian b a hd)
    (denseRange_hardSphereResolvent b a hd) ?_ 1 ?_
  · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    have hR := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_hardSphereResolvent b a)) x y
    have hx := eq_sub_of_add_eq (shiftedHardSphereHamiltonian_resolvent b a hd x)
    have hy := eq_sub_of_add_eq (shiftedHardSphereHamiltonian_resolvent b a hd y)
    change ⟪hardSphereHamiltonian b a hd ⟨hardSphereResolvent b a x, ⟨x, rfl⟩⟩,
      hardSphereResolvent b a y⟫_ℂ =
      ⟪hardSphereResolvent b a x, hardSphereHamiltonian b a hd ⟨hardSphereResolvent b a y, ⟨y, rfl⟩⟩⟫_ℂ
    calc
      _ = ⟪x - hardSphereResolvent b a x, hardSphereResolvent b a y⟫_ℂ :=
        congrArg (fun z ↦ ⟪z, hardSphereResolvent b a y⟫_ℂ) hx
      _ = ⟪hardSphereResolvent b a x, y - hardSphereResolvent b a y⟫_ℂ := by
        rw [inner_sub_left, inner_sub_right]
        exact congrArg (fun z : ℂ ↦ z - ⟪hardSphereResolvent b a x, hardSphereResolvent b a y⟫_ℂ) hR.symm
      _ = _ := congrArg (fun z ↦ ⟪hardSphereResolvent b a x, z⟫_ℂ) hy.symm
  · intro x
    refine ⟨⟨hardSphereResolvent b a x, ⟨x, rfl⟩⟩, ?_⟩
    simpa only [Complex.ofReal_one, one_smul] using shiftedHardSphereHamiltonian_resolvent b a hd x

end
end BoseEinstein
