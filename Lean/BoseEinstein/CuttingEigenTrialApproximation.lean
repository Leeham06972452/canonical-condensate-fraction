import BoseEinstein.CuttingCoreOrthonormal
import BoseEinstein.CuttingClosedMeasurement

/-!
# Finite smooth families near the retained Dirichlet spectrum
-/

namespace BoseEinstein

open Filter Set Topology
open scoped InnerProductSpace

noncomputable section

set_option maxHeartbeats 1800000 in
/-- A finite selection of Dirichlet eigenstates has a smooth orthonormal
approximation with arbitrarily small energy error. -/
theorem exists_smooth_orthonormal_cuttingDirichletTrials {I : Type*} [Fintype I]
    (b : Box) (v : Interaction) (w : ℝ) (ix : I → CuttingDirichletIndex b v w)
    (hix : Function.Injective ix) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : I → SmoothTest b v,
      (∀ i (σ : Equiv.Perm (Fin b.particles)) X, (f i).toFun (relabelConfiguration b σ X) = (f i).toFun X) ∧
      (∀ i, tsupport (f i).toFun ⊆ cuttingDirichletSupport b w) ∧
      Orthonormal ℂ (fun i ↦ (f i).jet.1) ∧
      ∀ i, quadraticEnergy b v (f i).jet < cuttingDirichletEnergy b v w (ix i) + ε := by
  let J : HilbertJet b →L[ℂ] ConfigurationL2 b :=
    (ContinuousLinearMap.fst ℂ _ _).comp (hilbertJetEquiv b).toContinuousLinearMap
  let S := (cuttingDirichletSmoothSubmodule b v w).map (hilbertFormDomain b v).subtype
  let U (i : I) := (cuttingDirichletEigenTrial b v w (ix i)).val
  have hCore : (S : Set (HilbertJet b)) = Subtype.val '' cuttingDirichletCore b v w := by
    rw [show S = (cuttingDirichletSmoothSubmodule b v w).map (hilbertFormDomain b v).subtype from rfl,
      Submodule.map_coe]
    rfl
  have hU (i : I) : U i ∈ closure (S : Set (HilbertJet b)) := by
    rw [hCore, ← coe_cuttingDirichletDomain_eq_closure_core]
    exact cuttingDirichletEigenTrial_mem b v w (ix i)
  let V (i : I) := formEmbedding b v (cuttingDirichletEigenTrial b v w (ix i))
  have hV : Orthonormal ℂ V := (orthonormal_cuttingDirichletEigenTrial b v w).comp ix hix
  have hOrtho : Orthonormal ℂ (J ∘ U) := by
    change Orthonormal ℂ ((bosonicSubmodule b).subtypeₗᵢ ∘ V)
    exact (bosonicSubmodule b).subtypeₗᵢ.orthonormal_comp_iff.mpr hV
  obtain ⟨A, hMem, hT, hOrth⟩ := exists_orthonormal_coreSequence J S U hU hOrtho
  have hEnergy (i : I) : Tendsto (fun m ↦ quadraticEnergy b v (hilbertJetEquiv b (A m i)))
      atTop (𝓝 (cuttingDirichletEnergy b v w (ix i))) := by
    have hcont := (continuous_quadraticEnergy_cut b v).comp (hilbertJetEquiv b).continuous
    have h := (hcont.tendsto (U i)).comp (hT i)
    change Tendsto (fun m ↦ quadraticEnergy b v (hilbertJetEquiv b (A m i))) atTop
      (𝓝 (quadraticEnergy b v (hilbertJetEquiv b (cuttingDirichletEigenTrial b v w (ix i)).val))) at h
    rwa [cuttingDirichletEigenTrial_energy] at h
  have hE (i : I) : ∀ᶠ m in atTop,
      quadraticEnergy b v (hilbertJetEquiv b (A m i)) < cuttingDirichletEnergy b v w (ix i) + ε :=
    (tendsto_order.1 (hEnergy i)).2 _ (lt_add_of_pos_right _ hε)
  obtain ⟨m, hO, he⟩ := (hOrth.and (Filter.eventually_all.2 hE)).exists
  have hS (i : I) : ∃ f : SmoothTest b v,
      ∃ hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X,
        tsupport f.toFun ⊆ cuttingDirichletSupport b w ∧ (f.toBosonicFormTrial hf).val = A m i := by
    have hi := hMem m i
    change A m i ∈ (S : Set (HilbertJet b)) at hi
    rw [hCore] at hi
    obtain ⟨x, hx, hval⟩ := hi
    obtain ⟨f, hf, hSupp, hEq⟩ := hx
    exact ⟨f, hf, hSupp, hEq ▸ hval⟩
  choose f hf hSupp hVal using hS
  have hJet (i : I) : hilbertJetEquiv b (A m i) = (f i).jet := by
    rw [← hVal i]
    exact (hilbertJetEquiv b).apply_symm_apply _
  have hPhysical (i : I) : (J ∘ A m) i = (f i).jet.1 := congrArg Prod.fst (hJet i)
  refine ⟨f, hf, hSupp, ?_, ?_⟩
  · rw [← show J ∘ A m = (fun i ↦ (f i).jet.1) from funext hPhysical]
    exact hO
  · intro i
    rw [← hJet i]
    exact he i

end
end BoseEinstein
