import BoseEinstein.Model

/-!
# The bosonic Hilbert space

The position-space permutation actions are isometries for the product volume.
Their common fixed space realizes the symmetric Hilbert space of Section 1.
-/

namespace BoseEinstein

open MeasureTheory

noncomputable section

def relabelConfiguration (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    Configuration b ≃ᵐ Configuration b :=
  MeasurableEquiv.piCongrLeft (fun _ ↦ Torus b.side) σ.symm

@[simp] theorem relabelConfiguration_apply (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (X : Configuration b) (i : Fin b.particles) :
    relabelConfiguration b σ X i = X (σ i) := by
  simp [relabelConfiguration, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

theorem measurePreserving_relabelConfiguration (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    MeasurePreserving (relabelConfiguration b σ) volume volume :=
  MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ Torus b.side) σ.symm

def relabelL2 (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    ConfigurationL2 b →ₗᵢ[ℂ] ConfigurationL2 b :=
  Lp.compMeasurePreservingₗᵢ ℂ (relabelConfiguration b σ) (measurePreserving_relabelConfiguration b σ)

theorem relabelL2_ae_eq (b : Box) (σ : Equiv.Perm (Fin b.particles)) (ψ : ConfigurationL2 b) :
    relabelL2 b σ ψ =ᵐ[volume] fun X ↦ ψ (fun i ↦ X (σ i)) := by
  have h := Lp.coeFn_compMeasurePreserving ψ (measurePreserving_relabelConfiguration b σ)
  refine h.trans (Filter.Eventually.of_forall fun X ↦ ?_)
  change ψ (relabelConfiguration b σ X) = ψ (fun i ↦ X (σ i))
  congr 1
  funext i
  exact relabelConfiguration_apply b σ X i

theorem isBosonic_iff_fixed (b : Box) (ψ : ConfigurationL2 b) :
    IsBosonic b ψ ↔ ∀ σ : Equiv.Perm (Fin b.particles), relabelL2 b σ ψ = ψ := by
  constructor
  · intro h σ
    exact Lp.ext ((relabelL2_ae_eq b σ ψ).trans (h σ))
  · intro h σ
    have hσ := relabelL2_ae_eq b σ ψ
    rw [h σ] at hσ
    exact hσ.symm

private def relabelDifference (b : Box) (σ : Equiv.Perm (Fin b.particles)) :
    ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  (relabelL2 b σ).toContinuousLinearMap - ContinuousLinearMap.id ℂ (ConfigurationL2 b)

def bosonicSubmodule (b : Box) : Submodule ℂ (ConfigurationL2 b) :=
  ⨅ σ : Equiv.Perm (Fin b.particles), (relabelDifference b σ).ker

@[simp] theorem mem_bosonicSubmodule (b : Box) (ψ : ConfigurationL2 b) :
    ψ ∈ bosonicSubmodule b ↔ IsBosonic b ψ := by
  rw [isBosonic_iff_fixed]
  simp only [bosonicSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
  refine forall_congr' (fun σ ↦ ?_)
  change relabelL2 b σ ψ - ψ = 0 ↔ relabelL2 b σ ψ = ψ
  exact sub_eq_zero

theorem isClosed_bosonicSubmodule (b : Box) :
    IsClosed (bosonicSubmodule b : Set (ConfigurationL2 b)) := by
  rw [bosonicSubmodule, Submodule.coe_iInf]
  exact isClosed_iInter fun σ ↦ (relabelDifference b σ).isClosed_ker

abbrev BosonicL2 (b : Box) := bosonicSubmodule b

instance (b : Box) : CompleteSpace (BosonicL2 b) :=
  (isClosed_bosonicSubmodule b).isComplete.completeSpace_coe

end
end BoseEinstein
