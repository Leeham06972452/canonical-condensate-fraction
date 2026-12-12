import BoseEinstein.BosonicSpace

/-!
# Permutation averaging

The average of all labelled relabellings is the orthogonal projection onto
the bosonic sector. The pointwise formula uses the same factorial
normalization as the permutation sum in the cycle law.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped InnerProductSpace

noncomputable section

theorem relabelL2_mul (b : Box) (σ τ : Equiv.Perm (Fin b.particles)) (f : ConfigurationL2 b) :
    relabelL2 b σ (relabelL2 b τ f) = relabelL2 b (σ * τ) f := by
  apply Lp.ext
  have hτ := (relabelL2_ae_eq b τ f).comp_tendsto
    (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.tendsto_ae
  filter_upwards [relabelL2_ae_eq b σ (relabelL2 b τ f), relabelL2_ae_eq b (σ * τ) f, hτ] with X hσ hστ hτ
  change relabelL2 b τ f (relabelConfiguration b σ X) =
    f (fun i ↦ relabelConfiguration b σ X (τ i)) at hτ
  have hX : (fun i ↦ X (σ i)) = relabelConfiguration b σ X :=
    (funext (relabelConfiguration_apply b σ X)).symm
  rw [hσ, hX, hτ, hστ]
  simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply]

/-- The factorial-normalized sum of all relabelling operators. -/
def bosonicSymmetrization (b : Box) : ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  (b.particles.factorial : ℂ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin b.particles), (relabelL2 b σ).toContinuousLinearMap

theorem bosonicSymmetrization_apply (b : Box) (f : ConfigurationL2 b) :
    bosonicSymmetrization b f =
      (b.particles.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin b.particles), relabelL2 b σ f := by
  simp only [bosonicSymmetrization, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap]

private theorem bosonicSymmetrization_mem (b : Box) (f : ConfigurationL2 b) :
    bosonicSymmetrization b f ∈ bosonicSubmodule b := by
  rw [mem_bosonicSubmodule, isBosonic_iff_fixed, bosonicSymmetrization_apply]
  intro σ
  rw [map_smul, map_sum]
  simp only [relabelL2_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin b.particles) ↦ relabelL2 b τ f)

theorem bosonicSymmetrization_eq_starProjection (b : Box) :
    bosonicSymmetrization b = (bosonicSubmodule b).starProjection := by
  apply ContinuousLinearMap.ext
  intro f
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (bosonicSymmetrization_mem b f)
  intro g hg
  have hgfix := (isBosonic_iff_fixed b g).mp ((mem_bosonicSubmodule b g).mp hg)
  have hpair (σ : Equiv.Perm (Fin b.particles)) : ⟪relabelL2 b σ f, g⟫_ℂ = ⟪f, g⟫_ℂ := by
    calc
      _ = ⟪relabelL2 b σ f, relabelL2 b σ g⟫_ℂ :=
        congrArg (fun z : ConfigurationL2 b ↦ ⟪relabelL2 b σ f, z⟫_ℂ) (hgfix σ).symm
      _ = _ := (relabelL2 b σ).inner_map_map f g
  rw [inner_sub_left, bosonicSymmetrization_apply, inner_smul_left, sum_inner]
  simp only [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, map_inv₀, Complex.conj_natCast]
  have hne : (b.particles.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, sub_self]

theorem bosonicSymmetrization_ae_eq (b : Box) (f : ConfigurationL2 b) :
    bosonicSymmetrization b f =ᵐ[volume] fun X ↦
      (b.particles.factorial : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin b.particles), f (relabelConfiguration b σ X) := by
  rw [bosonicSymmetrization_apply]
  filter_upwards [Lp.coeFn_smul (b.particles.factorial : ℂ)⁻¹
    (∑ σ : Equiv.Perm (Fin b.particles), relabelL2 b σ f),
    Lp.coeFn_finsetSum Finset.univ (fun σ : Equiv.Perm (Fin b.particles) ↦ relabelL2 b σ f),
    ae_all_iff.mpr (fun σ : Equiv.Perm (Fin b.particles) ↦ relabelL2_ae_eq b σ f)] with X hsmul hsum hσ
  rw [hsmul, Pi.smul_apply, hsum, Finset.sum_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [hσ σ]
  congr 1
  exact (funext (relabelConfiguration_apply b σ X)).symm

end
end BoseEinstein
