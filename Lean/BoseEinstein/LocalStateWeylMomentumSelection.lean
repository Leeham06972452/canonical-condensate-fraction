import BoseEinstein.LocalStateWeylOccupationPhase
import BoseEinstein.SectorModeMeasurement

/-!
# Momentum selection for translation-invariant canonical density matrices
-/

namespace BoseEinstein

open InnerProductSpace
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

section

variable {K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def spectralWaveDensity (w : K → ℝ) (ψ : K → H) : H →L[ℂ] H :=
  ∑' i, (w i : ℂ) • rankOne ℂ (ψ i) (ψ i)

private theorem spectralWaveDensity_entry (w : K → ℝ) (ψ : K → H)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (hψ : ∀ i, ‖ψ i‖ = 1) (a d : H) :
    ⟪a, spectralWaveDensity w ψ d⟫_ℂ = ∑' i, (w i : ℂ) * (⟪a, ψ i⟫_ℂ * ⟪ψ i, d⟫_ℂ) := by
  have hS : Summable (fun i ↦ (w i : ℂ) • rankOne ℂ (ψ i) (ψ i)) :=
    Summable.of_norm_bounded hs (fun i ↦ by rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hw i), norm_rankOne, hψ i, mul_one, mul_one])
  let eval := (innerSL ℂ a).comp (ContinuousLinearMap.apply ℂ H d)
  change eval (∑' i, (w i : ℂ) • rankOne ℂ (ψ i) (ψ i)) = _
  rw [eval.map_tsum hS]
  apply tsum_congr
  intro i
  change ⟪a, ((w i : ℂ) • rankOne ℂ (ψ i) (ψ i)) d⟫_ℂ = _
  rw [smul_apply, inner_smul_right, inner_right_rankOne_apply]

private theorem spectralWaveDensity_diagonal (w : K → ℝ) (ψ : K → H)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (hψ : ∀ i, ‖ψ i‖ = 1) (a : H) :
    ⟪a, spectralWaveDensity w ψ a⟫_ℂ = ((∑' i, w i * ‖⟪a, ψ i⟫_ℂ‖ ^ 2) : ℝ) := by
  rw [spectralWaveDensity_entry w ψ hw hs hψ]
  have hS : Summable (fun i ↦ w i * ‖⟪a, ψ i⟫_ℂ‖ ^ 2) :=
    (hs.mul_right (‖a‖ ^ 2)).of_nonneg_of_le (fun i ↦ mul_nonneg (hw i) (sq_nonneg _))
      (fun i ↦ by
        apply mul_le_mul_of_nonneg_left _ (hw i)
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        simpa only [hψ i, mul_one] using norm_inner_le_norm (𝕜 := ℂ) a (ψ i))
  rw [show ((∑' i, w i * ‖⟪a, ψ i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
    ∑' i, ((w i * ‖⟪a, ψ i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) from Complex.ofRealCLM.map_tsum hS]
  refine tsum_congr fun i ↦ ?_
  rw [← inner_conj_symm (ψ i) a, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_mul]

end

private theorem character_norm (L : SideLength) (k : Mode) (z : Torus L) :
    ‖physicalMomentumCharacter L k z‖ = 1 := by
  simp only [physicalMomentumCharacter, norm_prod, fourier_apply, Circle.norm_coe, Finset.prod_const_one]

private theorem exists_opposite_momentum_characters (L : SideLength) {k l : Mode} (h : k ≠ l) :
    ∃ z : Torus L, physicalMomentumCharacter L k z = -physicalMomentumCharacter L l z := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  let d := k j - l j
  let z : Torus L := Pi.single j (((L.val / 2 / (d : ℝ) : ℝ) : AddCircle L.val))
  have hd : d ≠ 0 := sub_ne_zero.mpr hj
  have hz : physicalMomentumCharacter L (k - l) z = -1 := by
    rw [physicalMomentumCharacter, Fintype.prod_eq_single j]
    · have he := fourier_add_half_inv_index hd L.property (0 : AddCircle L.val)
      rw [zero_add, fourier_eval_zero] at he
      simpa only [z, Pi.single_eq_same, Pi.sub_apply, d] using he
    · intro i hi
      rw [show z i = 0 from Pi.single_eq_of_ne hi _, fourier_eval_zero]
  refine ⟨z, ?_⟩
  have hmul : physicalMomentumCharacter L k z =
      physicalMomentumCharacter L (k - l) z * physicalMomentumCharacter L l z := by
    conv_lhs => rw [← sub_add_cancel k l]
    simp only [physicalMomentumCharacter, Pi.add_apply, fourier_add, Finset.prod_mul_distrib]
  rw [hmul, hz, neg_one_mul]

variable {b : Box} {v : Interaction}

/-- The canonical sector density matrix on the position Hilbert space. -/
def SectorSpectralTrial.waveDensity (s : SectorSpectralTrial b v) : ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  spectralWaveDensity s.weight (fun i ↦ (formEmbedding b v (s.state i)).val)

/-- The diagonal entry of the physical density is the corresponding
occupation measurement probability. -/
theorem SectorSpectralTrial.waveDensity_occupation_diagonal (s : SectorSpectralTrial b v)
    (n : Occupation b.particles) :
    ⟪occupationWave b n, s.waveDensity (occupationWave b n)⟫_ℂ = (s.modeProbability n : ℂ) := by
  rw [SectorSpectralTrial.waveDensity, spectralWaveDensity_diagonal s.weight
    (fun i ↦ (formEmbedding b v (s.state i)).val) s.weight_nonneg
      s.weight_sum.summable (fun i ↦ s.orthonormal_state.norm_eq_one i)]
  unfold SectorSpectralTrial.modeProbability spectralBasisWeights
  simp only [HilbertBasis.repr_apply_apply, occupationBasis_apply, Function.comp_apply]
  rfl

/-- Translation invariance of the canonical wave covariance preserves all
matrix elements, by polarization of the rank-one tests. -/
theorem SectorSpectralTrial.waveDensity_inner_translate (s : SectorSpectralTrial b v)
    (h : ∀ (z : Torus b.side) (a : ConfigurationL2 b),
      (∑' i, s.weight i * ‖⟪a, cuttingTranslationL2 b z (formEmbedding b v (s.state i)).val⟫_ℂ‖ ^ 2) =
        ∑' i, s.weight i * ‖⟪a, (formEmbedding b v (s.state i)).val⟫_ℂ‖ ^ 2)
    (z : Torus b.side) (a d : ConfigurationL2 b) :
    ⟪cuttingTranslationL2 b z a, s.waveDensity (cuttingTranslationL2 b z d)⟫_ℂ =
      ⟪a, s.waveDensity d⟫_ℂ := by
  let ψ (i : s.Index) := (formEmbedding b v (s.state i)).val
  let T := cuttingTranslationL2 b z
  let D := spectralWaveDensity s.weight ψ
  let D' := spectralWaveDensity s.weight (fun i ↦ T (ψ i))
  have hψ (i : s.Index) : ‖ψ i‖ = 1 := s.orthonormal_state.norm_eq_one i
  have hψ' (i : s.Index) : ‖T (ψ i)‖ = 1 := (T.norm_map _).trans (hψ i)
  have hD : D' = D := by
    apply ContinuousLinearMap.coe_injective
    apply (ext_inner_map D'.toLinearMap D.toLinearMap).1
    intro u
    change ⟪D' u, u⟫_ℂ = ⟪D u, u⟫_ℂ
    rw [← inner_conj_symm (D' u) u, ← inner_conj_symm (D u) u]
    dsimp only [D', D]
    rw [spectralWaveDensity_diagonal _ _ s.weight_nonneg s.weight_sum.summable hψ',
      spectralWaveDensity_diagonal _ _ s.weight_nonneg s.weight_sum.summable hψ]
    exact congrArg (fun x : ℝ ↦ conj (x : ℂ)) (h z u)
  change ⟪T a, D (T d)⟫_ℂ = ⟪a, D d⟫_ℂ
  calc
    _ = ⟪T a, D' (T d)⟫_ℂ := by rw [hD]
    _ = _ := by
      dsimp only [D', D]
      rw [spectralWaveDensity_entry _ _ s.weight_nonneg s.weight_sum.summable hψ',
        spectralWaveDensity_entry _ _ s.weight_nonneg s.weight_sum.summable hψ]
      simp_rw [T.inner_map_map]

/-- Distinct total momenta have zero mixed matrix element in a
translation-invariant physical canonical sector. -/
theorem SectorSpectralTrial.waveDensity_occupation_eq_zero_of_momentum_ne
    (s : SectorSpectralTrial b v)
    (h : ∀ (z : Torus b.side) (a : ConfigurationL2 b),
      (∑' i, s.weight i * ‖⟪a, cuttingTranslationL2 b z (formEmbedding b v (s.state i)).val⟫_ℂ‖ ^ 2) =
        ∑' i, s.weight i * ‖⟪a, (formEmbedding b v (s.state i)).val⟫_ℂ‖ ^ 2)
    (n m : Occupation b.particles) (hm : occupationTotalMomentum n ≠ occupationTotalMomentum m) :
    ⟪occupationWave b n, s.waveDensity (occupationWave b m)⟫_ℂ = 0 := by
  obtain ⟨z, hz⟩ := exists_opposite_momentum_characters b.side hm
  have hM := s.waveDensity_inner_translate h z (occupationWave b n) (occupationWave b m)
  rw [cuttingTranslationL2_occupationWave, cuttingTranslationL2_occupationWave, hz,
    map_smul, inner_smul_left, inner_smul_right, map_neg, ← mul_assoc, neg_mul] at hM
  let c := physicalMomentumCharacter b.side (occupationTotalMomentum m) z
  have hc : conj c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      character_norm b.side (occupationTotalMomentum m) z, one_pow, Complex.ofReal_one]
  change -(conj c * c) * _ = _ at hM
  rw [hc, neg_one_mul, neg_eq_self] at hM
  exact hM

end
end BoseEinstein
