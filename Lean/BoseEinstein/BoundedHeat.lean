import BoseEinstein.BoundedGibbs
import BoseEinstein.FreeHeatGenerator
import BoseEinstein.SoftHeatContinuity
import BoseEinstein.SoftPathDifference

/-!
# Feynman–Kac propagation for the bounded-repulsion Hamiltonian

The free and interaction difference quotients identify the right
derivative at zero on the Hamiltonian domain. The semigroup law then
gives a scalar evolution equation on each eigenstate. This identifies
the spectral Gibbs heat operator with the weighted Brownian operator
on the symmetric subspace.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped Topology ComplexConjugate InnerProductSpace

noncomputable section

private theorem ici_sdiff_singleton_eq_ioi (s : ℝ) : Ici s \ {s} = Ioi s := by
  ext t
  change s ≤ t ∧ t ≠ s ↔ s < t
  exact ⟨fun h ↦ lt_of_le_of_ne h.1 h.2.symm, fun h ↦ ⟨h.le, h.ne'⟩⟩

set_option maxHeartbeats 430000 in
theorem hasDerivWithinAt_softConfigurationHeat_zero (b : Box) (v : BoundedRepulsion)
    (ψ : (boundedHamiltonian b v).domain) :
    HasDerivWithinAt (fun t ↦ softConfigurationHeat b v t ψ.val.val) (-(boundedHamiltonian b v ψ).val)
      (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, ici_sdiff_singleton_eq_ioi]
  have hF := tendsto_freeTransition_differenceQuotient b ψ
  have hV := tendsto_softPathDifferenceQuotient b v ψ.val.val
  have h := hF.add hV
  have he : -(freeHamiltonian b ψ).val + -pairInteractionOperator b (.bounded v) ψ.val.val =
      -(boundedHamiltonian b v ψ).val := by
    change -(freeHamiltonian b ψ).val + -pairInteractionOperator b (.bounded v) ψ.val.val =
      -((freeHamiltonian b ψ).val + pairInteractionOperator b (.bounded v) ψ.val.val)
    exact (neg_add _ _).symm
  rw [he] at h
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact h.congr' (hpos.mono (fun t ht ↦ by
    change (t : ℂ)⁻¹ • (freeTransition b.particles b.side (max 0 t) ψ.val.val - ψ.val.val) +
      softPathDifferenceQuotient b v t ψ.val.val = slope (fun t ↦ softConfigurationHeat b v t ψ.val.val) 0 t
    rw [slope_def_module, sub_zero, softConfigurationHeat_zero, ContinuousLinearMap.id_apply,
      softConfigurationHeat_of_nonneg b v ht.le, softPathDifferenceQuotient_of_nonneg b v ht.le,
      max_eq_right ht.le, smul_apply, sub_apply, ← Complex.ofReal_inv, ← smul_add]
    have hab : (freeTransition b.particles b.side t ψ.val.val - ψ.val.val) +
        (softPathTransition b v t ht.le ψ.val.val - freeTransition b.particles b.side t ψ.val.val) =
          softPathTransition b v t ht.le ψ.val.val - ψ.val.val := by abel
    rw [hab]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) t⁻¹ _).symm))

private theorem hasDerivWithinAt_softConfigurationHeat_right (b : Box) (v : BoundedRepulsion)
    (g g' : ConfigurationL2 b) (hg : HasDerivWithinAt (fun t ↦ softConfigurationHeat b v t g) g' (Ici 0) 0)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t ↦ softConfigurationHeat b v t g) (softConfigurationHeat b v s g') (Ici s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope, ici_sdiff_singleton_eq_ioi] at hg ⊢
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] s, s < t := self_mem_nhdsWithin
  have hshift : Tendsto (fun t : ℝ ↦ t - s) (𝓝[>] s) (𝓝[>] 0) := by
    have hc : Continuous (fun t : ℝ ↦ t - s) := continuous_id.sub continuous_const
    have htend : Tendsto (fun t : ℝ ↦ t - s) (𝓝 s) (𝓝 (s - s)) := hc.continuousAt
    rw [sub_self] at htend
    exact tendsto_nhdsWithin_iff.mpr ⟨htend.mono_left nhdsWithin_le_nhds, hpos.mono (fun _ ht ↦ sub_pos.mpr ht)⟩
  have ha : Tendsto (softConfigurationHeat b v s) (𝓝 g') (𝓝 (softConfigurationHeat b v s g')) :=
    (softConfigurationHeat b v s).continuous.continuousAt
  exact (ha.comp (hg.comp hshift)).congr' (hpos.mono (fun t ht ↦ by
    have h := DFunLike.congr_fun (softConfigurationHeat_add b v hs (sub_nonneg.mpr ht.le)) g
    rw [add_sub_cancel, ContinuousLinearMap.comp_apply] at h
    change softConfigurationHeat b v s (slope (fun r ↦ softConfigurationHeat b v r g) 0 (t - s)) =
      slope (fun r ↦ softConfigurationHeat b v r g) s t
    rw [slope_def_module, slope_def_module, sub_zero, softConfigurationHeat_zero,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.map_smul_of_tower, map_sub, ← h]))

/-- Each interacting bosonic eigenvector has its Hamiltonian Boltzmann
factor under the labelled Brownian operator. -/
theorem softConfigurationHeat_boundedEigenbasis (b : Box) (v : BoundedRepulsion)
    {t : ℝ} (ht : 0 ≤ t) (i : BoundedEigenIndex b v) :
    softConfigurationHeat b v t (boundedEigenbasis b v i).val =
      (Real.exp (-t * boundedEigenenergy b v i) : ℂ) • (boundedEigenbasis b v i).val := by
  let ψ := boundedEigenbasis b v i
  let g : ConfigurationL2 b := ψ.val
  let E := boundedEigenenergy b v i
  let P : (boundedHamiltonian b v).domain := ⟨ψ, boundedEigenbasis_mem_boundedHamiltonianDomain b v i⟩
  have hE : boundedHamiltonian b v P = (E : ℂ) • ψ := boundedHamiltonian_boundedEigenbasis b v i
  have h₀ := hasDerivWithinAt_softConfigurationHeat_zero b v P
  rw [hE] at h₀
  have h₁ : HasDerivWithinAt (fun r ↦ softConfigurationHeat b v r g) ((-E : ℝ) • g) (Ici 0) 0 := by
    change HasDerivWithinAt (fun r ↦ softConfigurationHeat b v r g) (-(E • g)) (Ici 0) 0 at h₀
    rwa [← neg_smul] at h₀
  have hder (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun r ↦ softConfigurationHeat b v r g)
        ((-E) • softConfigurationHeat b v s g) (Ici s) s := by
    simpa only [ContinuousLinearMap.map_smul_of_tower] using
      hasDerivWithinAt_softConfigurationHeat_right b v g ((-E) • g) h₁ hs
  let F (r : ℝ) := Real.exp (E * r) • softConfigurationHeat b v r g
  have hFc : ContinuousOn F (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (continuousOn_softConfigurationHeat b v g))
  have hFd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt F 0 (Ici s) s := by
    have h := (((hasDerivAt_id s).const_mul E).exp.hasDerivWithinAt).smul (hder s hs)
    convert h using 1
    · rfl
    · simp [smul_smul, mul_comm]
  have hc := constant_of_has_deriv_right_zero (hFc.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
    (fun s hs ↦ hFd s hs.1) t ⟨ht, le_rfl⟩
  have hFt : Real.exp (E * t) • softConfigurationHeat b v t g = g := by
    simpa only [F, mul_zero, Real.exp_zero, one_smul, softConfigurationHeat_zero,
      ContinuousLinearMap.id_apply] using hc
  change softConfigurationHeat b v t g = (Real.exp (-t * E) : ℂ) • g
  calc
    _ = Real.exp (-t * E) • (Real.exp (E * t) • softConfigurationHeat b v t g) := by
      rw [smul_smul, ← Real.exp_add, show -t * E + E * t = 0 by ring, Real.exp_zero, one_smul]
    _ = _ := by rw [hFt]; rfl

theorem boundedEigenenergy_nonneg (b : Box) (v : BoundedRepulsion) (i : BoundedEigenIndex b v) :
    0 ≤ boundedEigenenergy b v i := by
  let ψ := boundedEigenbasis b v i
  have h := softConfigurationHeat_contraction b v 1 ψ.val
  change ‖softConfigurationHeat b v 1 (boundedEigenbasis b v i).val‖ ≤ ‖ψ‖ at h
  rw [softConfigurationHeat_boundedEigenbasis b v zero_le_one, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] at h
  change Real.exp (-(1 : ℝ) * boundedEigenenergy b v i) * ‖ψ‖ ≤ ‖ψ‖ at h
  rw [(boundedEigenbasis b v).orthonormal.norm_eq_one i, mul_one, Real.exp_le_one_iff] at h
  linarith

private def boundedHeatCoefficient (b : Box) (v : BoundedRepulsion) (t : ℝ) (i : BoundedEigenIndex b v) : ℂ :=
  (Real.exp (-max 0 t * boundedEigenenergy b v i) : ℝ)

private theorem norm_boundedHeatCoefficient_le (b : Box) (v : BoundedRepulsion) (t : ℝ)
    (i : BoundedEigenIndex b v) : ‖boundedHeatCoefficient b v t i‖ ≤ 1 := by
  rw [boundedHeatCoefficient, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_left _ _))
    (boundedEigenenergy_nonneg b v i))

/-- Exponentiation of the bounded-repulsion Hamiltonian on its eigenbasis. -/
def boundedHeat (b : Box) (v : BoundedRepulsion) (t : ℝ) : BosonicL2 b →L[ℂ] BosonicL2 b :=
  diagonalInBasis (boundedEigenbasis b v) (boundedHeatCoefficient b v t) zero_le_one
    (norm_boundedHeatCoefficient_le b v t)

theorem boundedHeat_eigenbasis (b : Box) (v : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t)
    (i : BoundedEigenIndex b v) :
    boundedHeat b v t (boundedEigenbasis b v i) =
      (Real.exp (-t * boundedEigenenergy b v i) : ℂ) • boundedEigenbasis b v i := by
  rw [boundedHeat, diagonalInBasis_apply_basis, boundedHeatCoefficient, max_eq_right ht]

theorem softConfigurationHeat_comp_subtypeL (b : Box) (v : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t) :
    (softConfigurationHeat b v t).comp (bosonicSubmodule b).subtypeL =
      (bosonicSubmodule b).subtypeL.comp (boundedHeat b v t) := by
  have hd : Dense (Submodule.span ℂ (Set.range (boundedEigenbasis b v)) : Set (BosonicL2 b)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, (boundedEigenbasis b v).dense_span]
    rfl
  apply ContinuousLinearMap.ext_on hd
  rintro _ ⟨i, rfl⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, boundedHeat_eigenbasis b v ht i, map_smul]
  exact softConfigurationHeat_boundedEigenbasis b v ht i

theorem boundedHeat_pathPairing (b : Box) (v : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t) (f g : BosonicL2 b) :
    ⟪f, boundedHeat b v t g⟫_ℂ =
      ∫ ω, conj (f.val (ω 0)) * (softPathWeight b v t ω : ℂ) * g.val (ω 1)
        ∂freePathLaw b.particles b.side t := by
  have h := DFunLike.congr_fun (softConfigurationHeat_comp_subtypeL b v ht) g
  change softConfigurationHeat b v t g.val = (boundedHeat b v t g).val at h
  change ⟪f.val, (boundedHeat b v t g).val⟫_ℂ = _
  rw [← h, softConfigurationHeat_of_nonneg b v ht]
  exact softPathTransition_pairing b v t ht f.val g.val

theorem boundedPartitionFunction_pathPairings (b : Box) (v : BoundedRepulsion) (T : Temperature) :
    partitionFunction (boundedEigenenergy b v) T =
      ∑' i : BoundedEigenIndex b v,
        (∫ ω, conj ((boundedEigenbasis b v i).val (ω 0)) * (softPathWeight b v T.val⁻¹ ω : ℂ) *
          (boundedEigenbasis b v i).val (ω 1) ∂freePathLaw b.particles b.side T.val⁻¹).re := by
  let t := T.val⁻¹
  have ht : 0 ≤ t := (inv_pos.2 T.property).le
  apply tsum_congr
  intro i
  let ψ := boundedEigenbasis b v i
  have hψ : ‖ψ‖ = 1 := (boundedEigenbasis b v).orthonormal.norm_eq_one i
  have hPair := boundedHeat_pathPairing b v ht ψ ψ
  have hEq : ⟪ψ, boundedHeat b v t ψ⟫_ℂ = (Real.exp (-t * boundedEigenenergy b v i) : ℂ) := by
    rw [show boundedHeat b v t ψ = (Real.exp (-t * boundedEigenenergy b v i) : ℂ) • ψ
      from boundedHeat_eigenbasis b v ht i, inner_smul_right ψ ψ,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ, hψ]
    norm_num
  have hboltzmann : boltzmannWeight (boundedEigenenergy b v) T i = Real.exp (-t * boundedEigenenergy b v i) := by
    unfold boltzmannWeight
    congr 1
    simp only [t, div_eq_mul_inv]
    ring
  exact hboltzmann.trans (by
    simpa only [Complex.ofReal_re, t, ψ] using congrArg Complex.re (hEq.symm.trans hPair))

end
end BoseEinstein
