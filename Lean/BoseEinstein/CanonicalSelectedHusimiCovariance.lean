import BoseEinstein.CanonicalSelectedHusimiTranslation
import BoseEinstein.CanonicalSelectedHusimiMoments
import BoseEinstein.LocalStateWeylMomentumSelection

/-!
# Off-diagonal Husimi covariances of physical canonical outcomes
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal

noncomputable section

open private exists_opposite_momentum_characters character_norm
  from BoseEinstein.LocalStateWeylMomentumSelection

/-- Under canonical translation invariance, distinct selected momenta have
zero off-diagonal Husimi second moment. -/
theorem SectorSpectralTrial.integral_selectedHusimi_conj_mul_eq_zero {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (hs : s.selectedHusimiWaveStationary) (S : Finset Mode)
    {j k : S} (hjk : j ≠ k) :
    (∫ z, conj (z j) * z k ∂s.selectedHusimiMeasure S) = 0 := by
  obtain ⟨x, hx⟩ := exists_opposite_momentum_characters b.side
    (fun h : j.val = k.val ↦ hjk (Subtype.ext h))
  let a := physicalMomentumCharacter b.side (k : Mode) x
  let μ := s.selectedHusimiMeasure S
  let T := selectedHusimiRotate b.side S x
  let F (z : S → ℂ) := conj (z j) * z k
  have hF : Measurable F := (Complex.continuous_conj.comp (continuous_apply j)).measurable.mul
    (measurable_pi_apply k)
  have hT : Measurable T := Measurable.of_eval (fun _ ↦ measurable_const.mul (measurable_pi_apply _))
  have hμ : μ.map T = μ := s.selectedHusimiMeasure_map_rotate hs S x
  have ha : conj a * a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ‖a‖ = 1 from character_norm _ _ _, one_pow, Complex.ofReal_one]
  have hpoint (z : S → ℂ) : F (T z) = -(F z) := by
    change conj (physicalMomentumCharacter b.side (j : Mode) x * z j) * (a * z k) =
      -(conj (z j) * z k)
    rw [hx, map_mul, map_neg]
    linear_combination (-conj (z j) * z k) * ha
  have h : (∫ z, F z ∂μ) = -(∫ z, F z ∂μ) := by
    calc
      _ = ∫ z, F z ∂μ.map T := by rw [hμ]
      _ = ∫ z, F (T z) ∂μ := integral_map hT.aemeasurable hF.aestronglyMeasurable
      _ = _ := by simp_rw [hpoint, integral_neg]
  exact neg_eq_self.mp h.symm

variable {b : Box} {v : Interaction}

theorem SectorSpectralTrial.integrable_selectedHusimi_coordinate_norm_sq (s : SectorSpectralTrial b v)
    (S : Finset Mode) (j : S) : Integrable (fun z ↦ ‖z j‖ ^ 2) (s.selectedHusimiMeasure S) := by
  refine (lintegral_ofReal_ne_top_iff_integrable ((continuous_apply j).norm.pow 2).measurable.aestronglyMeasurable
    (Eventually.of_forall (fun _ ↦ sq_nonneg _))).1 ?_
  exact ((s.lintegral_selectedHusimi_coordinate_norm_sq_le S j).trans_lt (by simp)).ne

private theorem integrable_selectedHusimi_conj_mul (s : SectorSpectralTrial b v) (S : Finset Mode) (j k : S) :
    Integrable (fun z ↦ conj (z j) * z k) (s.selectedHusimiMeasure S) := by
  have hB := ((s.integrable_selectedHusimi_coordinate_norm_sq S j).add
    (s.integrable_selectedHusimi_coordinate_norm_sq S k)).div_const 2
  apply hB.mono' ((Complex.continuous_conj.comp (continuous_apply j)).mul (continuous_apply k)).measurable.aestronglyMeasurable
  refine Eventually.of_forall (fun z ↦ ?_)
  change ‖conj (z j) * z k‖ ≤ (‖z j‖ ^ 2 + ‖z k‖ ^ 2) / 2
  rw [norm_mul, Complex.norm_conj]
  nlinarith only [sq_nonneg (‖z j‖ - ‖z k‖)]

/-- The physical simultaneous outcome covariance is diagonal on all
finite linear combinations of distinct selected modes. -/
theorem SectorSpectralTrial.integral_selectedHusimi_linear_norm_sq (s : SectorSpectralTrial b v)
    (hs : s.selectedHusimiWaveStationary) (S : Finset Mode) (c : S → ℂ) :
    (∫ z, ‖∑ j, conj (z j) * c j‖ ^ 2 ∂s.selectedHusimiMeasure S) =
      ∑ j, ‖c j‖ ^ 2 * ∫ z, ‖z j‖ ^ 2 ∂s.selectedHusimiMeasure S := by
  classical
  let μ := s.selectedHusimiMeasure S
  let K (j k : S) (z : S → ℂ) := (c j * conj (c k)) * (conj (z j) * z k)
  have hK (j k : S) : Integrable (K j k) μ := (integrable_selectedHusimi_conj_mul s S j k).const_mul _
  have heq (z : S → ℂ) : ((‖∑ j, conj (z j) * c j‖ ^ 2 : ℝ) : ℂ) = ∑ j, ∑ k, K j k z := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr rfl (fun k _ ↦ ?_))
    unfold K
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, integral_congr_ae (Eventually.of_forall heq),
    integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun k _ ↦ hK j k)), Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [integral_finsetSum _ (fun k _ ↦ hK j k), Fintype.sum_eq_single j]
  · change (∫ z, (c j * conj (c j)) * (conj (z j) * z j) ∂μ) = _
    rw [integral_const_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul,
      ← integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun z ↦ by
      change conj (z j) * z j = (‖z j‖ ^ 2 : ℝ)
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq])
  · intro k hk
    change (∫ z, (c j * conj (c k)) * (conj (z j) * z k) ∂μ) = 0
    rw [integral_const_mul, s.integral_selectedHusimi_conj_mul_eq_zero hs S hk.symm, mul_zero]

end
end BoseEinstein
