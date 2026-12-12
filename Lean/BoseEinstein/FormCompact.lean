import BoseEinstein.FormHilbert
import BoseEinstein.KineticForm

/-!
# Compact embedding of the form domain

Particle-permutation orbits preserve both Fourier probability and kinetic
energy. The kinetic form in these coordinates therefore gives the norm of
each gradient jet and a compact embedding into the physical space.
-/

namespace BoseEinstein

open scoped InnerProductSpace

noncomputable section

theorem formEmbedding_kinetic_hasSum (b : Box) (v : Interaction)
    (u : hilbertFormDomain b v) :
    HasSum (fun n ↦ occupationKineticEnergy b.side n *
      ‖(occupationBasis b).repr (formEmbedding b v u) n‖ ^ 2)
      (∑ p : Direction b, ‖(hilbertJetEquiv b u.val).2 p‖ ^ 2) := by
  apply hasSum_weightedOccupation
  exact (hasFourierGradient_of_mem_formDomain b v
    ((mem_hilbertFormDomain b v u.val).1 u.property)).kineticEnergy_hasSum

private theorem formEmbedding_mem_range (b : Box) (v : Interaction)
    (u : hilbertFormDomain b v) : formEmbedding b v u ∈ Set.range (kineticFormEmbedding b) :=
  (mem_range_kineticFormEmbedding_iff b _).2 (formEmbedding_kinetic_hasSum b v u).summable

private def formCoordinate (b : Box) (v : Interaction) (u : hilbertFormDomain b v) :
    KineticFormCoordinates b :=
  (formEmbedding_mem_range b v u).choose

private theorem kineticFormEmbedding_formCoordinate (b : Box) (v : Interaction)
    (u : hilbertFormDomain b v) : kineticFormEmbedding b (formCoordinate b v u) = formEmbedding b v u :=
  (formEmbedding_mem_range b v u).choose_spec

private def formCoordinateIsometry (b : Box) (v : Interaction) :
    hilbertFormDomain b v →ₗᵢ[ℂ] KineticFormCoordinates b where
  toFun := formCoordinate b v
  map_add' u w := by
    apply kineticFormEmbedding_injective b
    simp only [map_add, kineticFormEmbedding_formCoordinate]
  map_smul' c u := by
    apply kineticFormEmbedding_injective b
    simp only [map_smul, kineticFormEmbedding_formCoordinate, RingHom.id_apply]
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    have hs := kineticForm_hasSum b (formCoordinate b v u)
    rw [kineticFormEmbedding_formCoordinate] at hs
    have he := hs.unique (formEmbedding_kinetic_hasSum b v u)
    change ‖formCoordinate b v u‖ ^ 2 = ‖u.val‖ ^ 2
    rw [hilbertJet_norm_sq, ← formEmbedding_val b v u]
    change ‖formCoordinate b v u‖ ^ 2 =
      ‖formEmbedding b v u‖ ^ 2 + ∑ p : Direction b, ‖(hilbertJetEquiv b u.val).2 p‖ ^ 2
    linarith

theorem isCompactOperator_formEmbedding (b : Box) (v : Interaction) :
    IsCompactOperator (formEmbedding b v) := by
  have heq : (formEmbedding b v) = (kineticFormEmbedding b).comp
      (formCoordinateIsometry b v).toContinuousLinearMap := by
    ext u : 1
    exact (kineticFormEmbedding_formCoordinate b v u).symm
  rw [heq]
  exact (isCompactOperator_kineticFormEmbedding b).comp_clm _

end
end BoseEinstein
