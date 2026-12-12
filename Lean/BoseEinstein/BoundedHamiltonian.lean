import BoseEinstein.BosonicInteraction
import BoseEinstein.KineticDomain
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Hamiltonian for a bounded repulsion

The Hamiltonian adds the bounded pair multiplication operator to the free
Hamiltonian on its kinetic domain. At a shift exceeding the potential's
operator norm, the resolvent follows from the free resolvent and a Neumann
series.
-/

namespace BoseEinstein

open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-- Free kinetic energy plus the bounded periodized pair interaction. -/
def boundedHamiltonian (b : Box) (v : BoundedRepulsion) : BosonicL2 b →ₗ.[ℂ] BosonicL2 b where
  domain := (freeHamiltonian b).domain
  toFun := (freeHamiltonian b).toFun +
    (bosonicPairOperator b (.bounded v)).toLinearMap.comp (freeHamiltonian b).domain.subtype

theorem boundedHamiltonian_apply (b : Box) (v : BoundedRepulsion) (ψ : (boundedHamiltonian b v).domain) :
    boundedHamiltonian b v ψ = freeHamiltonian b ψ + bosonicPairOperator b (.bounded v) ψ.val := rfl

private def perturbationFactor (b : Box) (v : BoundedRepulsion) (s : ℝ) (hs : 0 < s) :
    BosonicL2 b →L[ℂ] BosonicL2 b :=
  1 + bosonicPairOperator b (.bounded v) * freeResolvent b s hs

private theorem isUnit_perturbationFactor (b : Box) (v : BoundedRepulsion) (s : ℝ) (hs : 0 < s)
    (hv : ‖bosonicPairOperator b (.bounded v)‖ < s) : IsUnit (perturbationFactor b v s hs) := by
  let V := bosonicPairOperator b (.bounded v)
  let R := freeResolvent b s hs
  have hn : ‖-(V * R)‖ < 1 := calc
    ‖-(V * R)‖ = ‖V * R‖ := norm_neg (V * R)
    _ ≤ ‖V‖ * ‖R‖ := V.opNorm_comp_le R
    _ ≤ ‖V‖ * s⁻¹ := mul_le_mul_of_nonneg_left (norm_freeResolvent_le b s hs) (norm_nonneg V)
    _ < 1 := by rwa [← div_eq_mul_inv, div_lt_one hs]
  have h := (Units.oneSub (-(V * R)) hn).isUnit
  change IsUnit (1 - -(V * R)) at h
  have heq : 1 - -(V * R) = perturbationFactor b v s hs := sub_neg_eq_add 1 (V * R)
  exact heq ▸ h

/-- The shifted inverse for shifts larger than the norm of the interaction. -/
def boundedResolvent (b : Box) (v : BoundedRepulsion) (s : ℝ) (hs : 0 < s) :
    BosonicL2 b →L[ℂ] BosonicL2 b :=
  freeResolvent b s hs * Ring.inverse (perturbationFactor b v s hs)

theorem boundedResolvent_mem_boundedHamiltonianDomain (b : Box) (v : BoundedRepulsion)
    (s : ℝ) (hs : 0 < s) (x : BosonicL2 b) :
    boundedResolvent b v s hs x ∈ (boundedHamiltonian b v).domain :=
  freeResolvent_mem_freeHamiltonianDomain b s hs _

private theorem shiftedBoundedHamiltonian_freeResolvent (b : Box) (v : BoundedRepulsion)
    (s : ℝ) (hs : 0 < s) (x : BosonicL2 b) :
    boundedHamiltonian b v ⟨freeResolvent b s hs x, freeResolvent_mem_freeHamiltonianDomain b s hs x⟩ +
      (s : ℂ) • freeResolvent b s hs x = perturbationFactor b v s hs x := by
  change (freeHamiltonian b ⟨freeResolvent b s hs x, freeResolvent_mem_freeHamiltonianDomain b s hs x⟩ +
    bosonicPairOperator b (.bounded v) (freeResolvent b s hs x)) + (s : ℂ) • freeResolvent b s hs x =
    x + bosonicPairOperator b (.bounded v) (freeResolvent b s hs x)
  rw [add_right_comm, shiftedFreeHamiltonian_freeResolvent]

theorem shiftedBoundedHamiltonian_boundedResolvent (b : Box) (v : BoundedRepulsion)
    (s : ℝ) (hs : 0 < s) (hv : ‖bosonicPairOperator b (.bounded v)‖ < s) (x : BosonicL2 b) :
    boundedHamiltonian b v ⟨boundedResolvent b v s hs x,
      boundedResolvent_mem_boundedHamiltonianDomain b v s hs x⟩ +
      (s : ℂ) • boundedResolvent b v s hs x = x := by
  let F := perturbationFactor b v s hs
  calc
    _ = (F * Ring.inverse F) x := shiftedBoundedHamiltonian_freeResolvent b v s hs _
    _ = x := by rw [Ring.mul_inverse_cancel _ (isUnit_perturbationFactor b v s hs hv), one_apply_eq_self]

theorem boundedResolvent_shiftedBoundedHamiltonian (b : Box) (v : BoundedRepulsion)
    (s : ℝ) (hs : 0 < s) (hv : ‖bosonicPairOperator b (.bounded v)‖ < s)
    (ψ : (boundedHamiltonian b v).domain) :
    boundedResolvent b v s hs (boundedHamiltonian b v ψ + (s : ℂ) • ψ.val) = ψ.val := by
  let F := perturbationFactor b v s hs
  let y := freeHamiltonian b ψ + (s : ℂ) • ψ.val
  have hR : freeResolvent b s hs y = ψ.val := freeResolvent_shiftedFreeHamiltonian b s hs ψ
  have hF : boundedHamiltonian b v ψ + (s : ℂ) • ψ.val = F y := by
    change _ = y + bosonicPairOperator b (.bounded v) (freeResolvent b s hs y)
    rw [hR, boundedHamiltonian_apply, add_right_comm]
  rw [hF]
  change freeResolvent b s hs ((Ring.inverse F * F) y) = ψ.val
  rw [Ring.inverse_mul_cancel _ (isUnit_perturbationFactor b v s hs hv), one_apply_eq_self, hR]

theorem isCompactOperator_boundedResolvent (b : Box) (v : BoundedRepulsion) (s : ℝ) (hs : 0 < s) :
    IsCompactOperator (boundedResolvent b v s hs) :=
  (isCompactOperator_freeResolvent b s hs).comp_clm _

theorem boundedResolvent_injective (b : Box) (v : BoundedRepulsion) (s : ℝ) (hs : 0 < s)
    (hv : ‖bosonicPairOperator b (.bounded v)‖ < s) : Function.Injective (boundedResolvent b v s hs) := by
  let F := perturbationFactor b v s hs
  have hF : IsUnit F := isUnit_perturbationFactor b v s hs hv
  intro x y hxy
  have h := congrArg (fun z ↦ F z) (freeResolvent_injective b s hs hxy)
  change (F * Ring.inverse F) x = (F * Ring.inverse F) y at h
  rw [Ring.mul_inverse_cancel F hF] at h
  exact h

theorem boundedHamiltonian_isFormalAdjoint (b : Box) (v : BoundedRepulsion) :
    (boundedHamiltonian b v).IsFormalAdjoint (boundedHamiltonian b v) := by
  intro ψ φ
  let V := bosonicPairOperator b (.bounded v)
  have hv : ⟪V ψ.val, φ.val⟫_ℂ = ⟪ψ.val, V φ.val⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_bosonicPairOperator b (.bounded v)))
      ψ.val φ.val
  change ⟪freeHamiltonian b ψ + V ψ.val, φ.val⟫_ℂ = ⟪ψ.val, freeHamiltonian b φ + V φ.val⟫_ℂ
  rw [inner_add_left, inner_add_right, freeHamiltonian_isFormalAdjoint b ψ φ, hv]

theorem isSelfAdjoint_boundedHamiltonian (b : Box) (v : BoundedRepulsion) :
    IsSelfAdjoint (boundedHamiltonian b v) := by
  let s := ‖bosonicPairOperator b (.bounded v)‖ + 1
  have hs : 0 < s := add_pos_of_nonneg_of_pos (norm_nonneg (bosonicPairOperator b (.bounded v))) zero_lt_one
  have hv : ‖bosonicPairOperator b (.bounded v)‖ < s := lt_add_of_pos_right _ zero_lt_one
  apply isSelfAdjoint_of_shift_surjective (A := boundedHamiltonian b v)
    (dense_freeHamiltonianDomain b) (boundedHamiltonian_isFormalAdjoint b v) s
  intro x
  exact ⟨⟨boundedResolvent b v s hs x, boundedResolvent_mem_boundedHamiltonianDomain b v s hs x⟩,
    shiftedBoundedHamiltonian_boundedResolvent b v s hs hv x⟩

theorem isSelfAdjoint_boundedResolvent (b : Box) (v : BoundedRepulsion) (s : ℝ) (hs : 0 < s)
    (hv : ‖bosonicPairOperator b (.bounded v)‖ < s) : IsSelfAdjoint (boundedResolvent b v s hs) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  let ψ : (boundedHamiltonian b v).domain :=
    ⟨boundedResolvent b v s hs x, boundedResolvent_mem_boundedHamiltonianDomain b v s hs x⟩
  let φ : (boundedHamiltonian b v).domain :=
    ⟨boundedResolvent b v s hs y, boundedResolvent_mem_boundedHamiltonianDomain b v s hs y⟩
  have hψ : boundedHamiltonian b v ψ + (s : ℂ) • ψ.val = x :=
    shiftedBoundedHamiltonian_boundedResolvent b v s hs hv x
  have hφ : boundedHamiltonian b v φ + (s : ℂ) • φ.val = y :=
    shiftedBoundedHamiltonian_boundedResolvent b v s hs hv y
  have h := shifted_inner_eq_of_isFormalAdjoint (boundedHamiltonian_isFormalAdjoint b v) s ψ φ
  rw [hψ, hφ] at h
  exact h.symm

end
end BoseEinstein
