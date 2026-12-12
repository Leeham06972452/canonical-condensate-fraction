import BoseEinstein.HalfPeriodSymmetrizedKernel
import BoseEinstein.HardSphereHeat

/-!
# Spectral expansion of the bosonic hard-sphere endpoint rows
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate InnerProductSpace

noncomputable section

theorem countable_hardSphereEigenIndex (b : Box) (a : {a : ℝ // 0 < a}) :
    Countable (HardSphereEigenIndex b a) := by
  let T : Temperature := ⟨1, zero_lt_one⟩
  let p := boltzmannWeight (hardSphereEigenenergy b a) T
  have hP : Summable p := (hardSphereBoltzmannTrace b a T).1
  have hu : Function.support p = univ :=
    Set.eq_univ_of_forall (fun i ↦ (boltzmannWeight_pos (hardSphereEigenenergy b a) T i).ne')
  exact Set.countable_univ_iff.mp (hu ▸ hP.countable_support)

set_option maxHeartbeats 1050000 in
private theorem projectedHardSphereKernelRow_inner_eigenvector_ae (b : Box)
    (a : {a : ℝ // 0 < a}) {t : ℝ} (ht : 0 < t) (i : HardSphereEigenIndex b a) :
    ∀ᵐ X ∂(volume : Measure (Configuration b)),
      ⟪projectedHeatKernelRow b (.hardSphere a) ht X, hardSphereEigenvector b a i⟫_ℂ =
        (Real.exp (-t * hardSphereEigenenergy b a i) : ℂ) * (hardSphereEigenvector b a i).val X := by
  let f := hardSphereEigenvector b a i
  let z : ℂ := Real.exp (-t * hardSphereEigenenergy b a i)
  have hE : labelledHeat b (.hardSphere a) t ht f.val = z • f.val :=
    killedTransition_hardSphereEigenvector b a ht i
  filter_upwards [labelledHeat_ae_inner_heatKernelRow b (.hardSphere a) ht f.val, Lp.coeFn_smul z f.val] with X hX hZ
  have hPr : ⟪projectedHeatKernelRow b (.hardSphere a) ht X, f⟫_ℂ =
      ⟪heatKernelRow b (.hardSphere a) ht X, f.val⟫_ℂ :=
    ((bosonicSubmodule b).inner_orthogonalProjectionOnto_eq_of_mem_right f
      (heatKernelRow b (.hardSphere a) ht X))
  change ⟪projectedHeatKernelRow b (.hardSphere a) ht X, f⟫_ℂ = z * f.val X
  rw [hPr, ← hX, hE]
  exact hZ

set_option maxHeartbeats 1350000 in
/-- Almost every row of the symmetrized endpoint kernel has the physical
Dirichlet eigenfunction expansion in the labelled configuration space. -/
theorem projectedHardSphereKernelRow_hasSum_ae (b : Box) (a : {a : ℝ // 0 < a}) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    let B := hardSphereEigenbasis b a
    let J := hardSphereZeroExtension b a
    ∀ᵐ X ∂(volume : Measure (Configuration b)),
      HasSum (fun i ↦ conj ((Real.exp (-(s + t) * hardSphereEigenenergy b a i) : ℂ) *
        J (B i) X) • J (B i)) (projectedHeatKernelRow b (.hardSphere a) (add_pos hs ht) X).val := by
  intro B J
  let _ := countable_hardSphereEigenIndex b a
  have hI := ae_all_iff.mpr (fun i ↦ projectedHardSphereKernelRow_inner_eigenvector_ae b a (add_pos hs ht) i)
  filter_upwards [projectedHeatKernelRow_add_ae b (.hardSphere a) hs ht, hI] with X hX hCoeff
  obtain ⟨r, hr⟩ := exists_hardSphereL2_killedTransition b a t (projectedHeatKernelRow b (.hardSphere a) hs X)
  have hr' : r.val = projectedHeatKernelRow b (.hardSphere a) (add_pos hs ht) X :=
    Subtype.ext (hr.trans hX.symm)
  have hR : J r = (projectedHeatKernelRow b (.hardSphere a) (add_pos hs ht) X).val :=
    congrArg Subtype.val hr'
  have he (i : HardSphereEigenIndex b a) : B.repr r i =
      conj ((Real.exp (-(s + t) * hardSphereEigenenergy b a i) : ℂ) * J (B i) X) := by
    rw [HilbertBasis.repr_apply_apply, ← inner_conj_symm (B i) r]
    congr 1
    change ⟪r.val, hardSphereEigenvector b a i⟫_ℂ =
      (Real.exp (-(s + t) * hardSphereEigenenergy b a i) : ℂ) * (hardSphereEigenvector b a i).val X
    rw [hr', hCoeff]
  have h := (B.hasSum_repr r).mapL J
  simpa only [map_smul, he, hR] using h

end
end BoseEinstein
