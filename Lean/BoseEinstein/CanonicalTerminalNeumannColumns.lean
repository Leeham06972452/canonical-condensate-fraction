import BoseEinstein.CanonicalTerminalColumnKinetic
import BoseEinstein.LocalNeumannRectangleBessel
import BoseEinstein.LocalCellCubes

/-! # Neumann kinetic control on the physical sharp-cut branches -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace
open private cutInsideMeasure_eq_pi from BoseEinstein.CanonicalTerminalOccupationProjection

noncomputable section

variable (b : Box) (S : Finset (Fin b.particles))
  (o : Fin 3 → ℝ) (l : ℝ)

/-- Flatten the retained particle coordinates to scalar Cartesian directions. -/
def cutNeumannFlat : LocalCubeInside b S ≃ᵐ (LocalCubeDirection b S → ℝ) where
  toEquiv :=
    { toFun := fun x p ↦ x p.1 p.2
      invFun := fun x i j ↦ x (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun := Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  measurable_invFun := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i, j)

private def cutNeumannCurry : (LocalCubeDirection b S → ℝ) →L[ℝ] LocalCubeInside b S :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (i, j)

private theorem cutNeumannCurry_flat (x : LocalCubeInside b S) :
    cutNeumannCurry b S (cutNeumannFlat b S x) = x := by
  funext i j
  rfl

private def cutNeumannOrigin (p : LocalCubeDirection b S) : ℝ := o p.2

private theorem measurePreserving_cutNeumannFlat :
    MeasurePreserving (cutNeumannFlat b S) (cutInsideMeasure b S (localHalfOpenCube o l))
      (localNeumannRectangleMeasure (cutNeumannOrigin b S o) l) := by
  refine ⟨(cutNeumannFlat b S).measurable, ?_⟩
  rw [localNeumannRectangleMeasure, localNeumannRectangle, volume_pi, Measure.restrict_pi_pi]
  refine (Measure.pi_eq (fun s hs ↦ ?_)).symm
  have hPre : cutNeumannFlat b S ⁻¹' (univ.pi s) = univ.pi (fun i ↦ univ.pi fun j ↦ s (i, j)) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, Prod.forall]
    rfl
  rw [Measure.map_apply (cutNeumannFlat b S).measurable (MeasurableSet.univ_pi hs), hPre,
    cutInsideMeasure_eq_pi, Measure.pi_pi, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [restrict_localHalfOpenCube_eq, localClosedCube, volume_pi, Measure.restrict_pi_pi, Measure.pi_pi]
  rfl

/-- Actual normalized Neumann cosine tensor in a physical sharp-cut branch. -/
def physicalCutNeumannMode (k : LocalCubeDirection b S → ℕ) :
    Lp ℂ 2 (cutInsideMeasure b S (localHalfOpenCube o l)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (cutNeumannFlat b S) (measurePreserving_cutNeumannFlat b S o l)
    (localNeumannRectangleModeL2 (cutNeumannOrigin b S o) l k)

theorem ae_physicalCutNeumannMode (k : LocalCubeDirection b S → ℕ) :
    (physicalCutNeumannMode b S o l k : LocalCubeInside b S → ℂ)
      =ᵐ[cutInsideMeasure b S (localHalfOpenCube o l)]
        fun x ↦ (localNeumannRectangleMode (cutNeumannOrigin b S o) l k (cutNeumannFlat b S x) : ℂ) :=
  (Lp.coeFn_compMeasurePreserving _ (measurePreserving_cutNeumannFlat b S o l)).trans
    ((measurePreserving_cutNeumannFlat b S o l).quasiMeasurePreserving.ae
      (ae_localNeumannRectangleModeL2 _ l k))

/-- The cut retains the usual Neumann kinetic weights in each Cartesian coordinate. -/
def physicalCutNeumannEnergy (k : LocalCubeDirection b S → ℕ) : ℝ :=
  ∑ p, (Real.pi * (k p : ℝ) / l) ^ 2

set_option maxHeartbeats 700000 in
/-- The local Neumann mode bound on a smooth sharp-cut fibre, with the exact
cut measure and the original Cartesian derivative directions. -/
theorem physicalCutNeumann_kineticBessel {l : ℝ} (hl : 0 < l)
    (D : Finset (LocalCubeDirection b S → ℕ)) (f : LocalCubeInside b S → ℂ)
    (hf : ContDiff ℝ 1 f) :
    (∑ k ∈ D, physicalCutNeumannEnergy b S l k *
      ‖∫ x, conj (physicalCutNeumannMode b S o l k x) * f x ∂cutInsideMeasure b S (localHalfOpenCube o l)‖ ^ 2) ≤
      ∑ p : LocalCubeDirection b S,
        ∫ x, ‖fderiv ℝ f x (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2 ∂cutInsideMeasure b S (localHalfOpenCube o l) := by
  let μ := cutInsideMeasure b S (localHalfOpenCube o l)
  let O := cutNeumannOrigin b S o
  let F := f ∘ cutNeumannCurry b S
  have hF : ContDiff ℝ 1 F := hf.comp (cutNeumannCurry b S).contDiff
  have hmp := measurePreserving_cutNeumannFlat b S o l
  have hCoeff (k : LocalCubeDirection b S → ℕ) :
      (∫ x, conj (physicalCutNeumannMode b S o l k x) * f x ∂μ) =
        ∫ x in localNeumannRectangle O l, (localNeumannRectangleMode O l k x : ℂ) * F x := by
    rw [← hmp.integral_comp (cutNeumannFlat b S).measurableEmbedding
      (fun x ↦ (localNeumannRectangleMode O l k x : ℂ) * F x)]
    apply integral_congr_ae
    filter_upwards [ae_physicalCutNeumannMode b S o l k] with x hx
    rw [hx, Complex.conj_ofReal]
    simp only [F, O, Function.comp_apply, cutNeumannCurry_flat]
  have hDirection (p : LocalCubeDirection b S) :
      cutNeumannCurry b S (Pi.single p 1) = Pi.single p.1 (Pi.single p.2 1) := by
    ext i j
    change (Pi.single p 1 : LocalCubeDirection b S → ℝ) (i, j) = _
    rcases p with ⟨a, c⟩
    by_cases hi : i = a <;> by_cases hj : j = c <;> simp [Pi.single, hi, hj]
  have hGrad (p : LocalCubeDirection b S) :
      (∫ x, ‖fderiv ℝ f x (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2 ∂μ) =
        ∫ x in localNeumannRectangle O l, ‖fderiv ℝ F x (Pi.single p 1)‖ ^ 2 := by
    rw [← hmp.integral_comp (cutNeumannFlat b S).measurableEmbedding
      (fun x ↦ ‖fderiv ℝ F x (Pi.single p 1)‖ ^ 2)]
    congr with x
    rw [show F = f ∘ cutNeumannCurry b S from rfl,
      fderiv_comp _ (hf.differentiable one_ne_zero).differentiableAt
        (cutNeumannCurry b S).differentiableAt, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, hDirection]
    rw [cutNeumannCurry_flat]
  change (∑ k ∈ D, physicalCutNeumannEnergy b S l k *
      ‖∫ x, conj (physicalCutNeumannMode b S o l k x) * f x ∂μ‖ ^ 2) ≤
    ∑ p : LocalCubeDirection b S, ∫ x, ‖fderiv ℝ f x (Pi.single p.1 (Pi.single p.2 1))‖ ^ 2 ∂μ
  simp_rw [hCoeff, hGrad]
  exact localNeumannRectangle_kineticBessel O hl D F hF

variable {l : ℝ}

private instance finite_cutNeumannCell :
    IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube o l)) := by
  rw [restrict_localHalfOpenCube_eq]
  constructor
  rw [Measure.restrict_apply_univ]
  exact (isCompact_localClosedCube o l).measure_lt_top

private instance finite_cutNeumannInside :
    IsFiniteMeasure (cutInsideMeasure b S (localHalfOpenCube o l)) := by
  rw [cutInsideMeasure_eq_pi]
  infer_instance

private instance finite_cutNeumannOutside :
    IsFiniteMeasure (cutOutsideMeasure b S (localHalfOpenCube o l)) := by
  unfold cutOutsideMeasure
  infer_instance

set_option maxHeartbeats 700000 in
/-- The physical sharp-cut columns satisfy the finite-dimensional Neumann
kinetic bound for the actual normalized cosine tensors. -/
theorem physicalCutNeumann_columnsKinetic_le (hl : 0 < l)
    (hSub : localHalfOpenCube o l ⊆ localHalfOpenCube 0 b.side.val)
    {J : Type*} (B : HilbertBasis J ℂ (Lp ℂ 2 (cutOutsideMeasure b S (localHalfOpenCube o l))))
    (D : Finset (LocalCubeDirection b S → ℕ)) {v : Interaction} {u : Jet b} (hu : u ∈ formDomain b v) :
    (∑' j, ∑ k ∈ D, physicalCutNeumannEnergy b S l k *
      ‖⟪physicalCutNeumannMode b S o l k, localExchangeOutputColumn
        (μ := cutInsideMeasure b S (localHalfOpenCube o l))
        (ν := cutOutsideMeasure b S (localHalfOpenCube o l))
        (localCubeCutRestrict b S (measurableSet_localHalfOpenCube o l) hSub u.1) (B j)⟫_ℂ‖ ^ 2) ≤
      ∑ p : LocalCubeDirection b S,
        ‖(localCubeCutRestrictJet b S (measurableSet_localHalfOpenCube o l) hSub u).2 p‖ ^ 2 :=
  cutBranch_columnsQuadraticForm_le_of_mem_formDomain b S (physicalCutNeumannMode b S o l) D
    (physicalCutNeumannEnergy b S l) (measurableSet_localHalfOpenCube o l) hSub B
    (fun f hf ↦ physicalCutNeumann_kineticBessel b S o hl D f (hf.of_le (by simp))) hu

end
end BoseEinstein
