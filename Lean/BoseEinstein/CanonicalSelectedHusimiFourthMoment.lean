import BoseEinstein.CanonicalSelectedHusimiCovariance

/-!
# Fourth-moment integrability of actual fixed-sector Husimi coordinates
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

noncomputable section

open private raiseHusimiCoordinate raiseHusimiCoordinate_injective finiteHusimiCoefficient_raise
  from BoseEinstein.FiniteModeHusimiMoments
open private selectedModeCounts_val_injective from BoseEinstein.CanonicalSelectedHusimi

private theorem lintegral_finiteHusimiAmplitude_coordinate_norm_four
    {A J : Type*} [Fintype A] [Fintype J]
    (n : A → J → ℕ) (hn : Function.Injective n) (c : A → ℂ) (j : J) :
    (∫⁻ z, ENNReal.ofReal (‖z j‖ ^ 4 * ‖finiteHusimiAmplitude n c z‖ ^ 2)) =
      ENNReal.ofReal (∑ a, ((n a j : ℝ) + 2) * (((n a j : ℝ) + 1) * ‖c a‖ ^ 2)) := by
  classical
  let d (a : A) : ℂ := (Real.sqrt ((n a j : ℝ) + 1) : ℂ) * c a
  let m (a : A) := raiseHusimiCoordinate j (n a)
  have hAmp (z : J → ℂ) : conj (z j) * finiteHusimiAmplitude n c z = finiteHusimiAmplitude m d z := by
    simp only [finiteHusimiAmplitude, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    have h := congrArg conj (finiteHusimiCoefficient_raise j (n a) z)
    simp only [map_mul, Complex.conj_ofReal] at h
    change _ = conj (finiteHusimiCoefficient (raiseHusimiCoordinate j (n a)) z) *
      ((Real.sqrt ((n a j : ℝ) + 1) : ℂ) * c a)
    linear_combination -c a * h
  have hPoint (z : J → ℂ) : ‖z j‖ ^ 4 * ‖finiteHusimiAmplitude n c z‖ ^ 2 =
      ‖z j‖ ^ 2 * ‖finiteHusimiAmplitude m d z‖ ^ 2 := by
    rw [← hAmp, norm_mul, Complex.norm_conj, mul_pow]
    ring
  simp_rw [hPoint]
  rw [lintegral_finiteHusimiAmplitude_coordinate_norm_sq m ((raiseHusimiCoordinate_injective j).comp hn) d]
  congr 1
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  have hj : m a j = n a j + 1 := Function.update_self _ _ _
  rw [hj]
  simp only [Nat.cast_add, Nat.cast_one, d, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity : 0 ≤ (n a j : ℝ) + 1)]
  ring

private theorem lintegral_selectedHusimiVectorDensity_coordinate_four_le (b : Box) (S : Finset Mode)
    (ψ : BosonicL2 b) (j : S) :
    (∫⁻ z, ENNReal.ofReal (‖z j‖ ^ 4) * selectedHusimiVectorDensity b S ψ z) ≤
      ENNReal.ofReal (((b.particles : ℝ) + 2) * ((b.particles : ℝ) + 1)) * ENNReal.ofReal (‖ψ‖ ^ 2) := by
  let n (a : SelectedModeCounts b.particles S) (k : S) := (a k : ℕ)
  let c (e : Mode →₀ ℕ) (a : SelectedModeCounts b.particles S) :=
    ⟪selectedOccupationVector b S (e, a), ψ⟫_ℂ
  let D (e : Mode →₀ ℕ) (z : S → ℂ) := ENNReal.ofReal (‖finiteHusimiAmplitude n (c e) z‖ ^ 2)
  let Q (z : S → ℂ) := ENNReal.ofReal (‖z j‖ ^ 4)
  let K := ((b.particles : ℝ) + 2) * ((b.particles : ℝ) + 1)
  have hD (e : Mode →₀ ℕ) : Measurable (D e) :=
    ((continuous_finiteHusimiAmplitude _ _).norm.pow 2).measurable.ennreal_ofReal
  have hQ : Measurable Q := ((continuous_apply j).norm.pow 4).measurable.ennreal_ofReal
  have hRow (e : Mode →₀ ℕ) : (∫⁻ z, Q z * D e z) ≤ ENNReal.ofReal K * ∫⁻ z, D e z := by
    unfold Q D
    simp_rw [← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) 4)]
    rw [lintegral_finiteHusimiAmplitude_coordinate_norm_four n selectedModeCounts_val_injective,
      lintegral_finiteHusimiAmplitude_norm_sq n selectedModeCounts_val_injective,
      ← ENNReal.ofReal_mul (by dsimp only [K]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun a _ ↦ ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have ha : (n a j : ℝ) ≤ b.particles := by
      exact_mod_cast Nat.le_of_lt_succ (a j).isLt
    exact mul_le_mul (add_le_add_left ha _) (add_le_add_left ha _) (by positivity) (by positivity)
  change (∫⁻ z, Q z * selectedHusimiVectorDensity b S ψ z) ≤ _
  rw [← lintegral_selectedHusimiVectorDensity b S ψ]
  simp only [selectedHusimiVectorDensity, selectedHusimiAnalyzer_overlap, ← ENNReal.tsum_mul_left]
  change (∫⁻ z, ∑' e, Q z * D e z) ≤ ENNReal.ofReal K * ∫⁻ z, ∑' e, D e z
  rw [lintegral_tsum (f := fun e z ↦ Q z * D e z) (fun e ↦ (hQ.mul (hD e)).aemeasurable),
    lintegral_tsum (fun e ↦ (hD e).aemeasurable), ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum hRow

variable {b : Box} {v : Interaction}

/-- Every coordinate of the canonical Husimi measurement has a finite
fourth moment, with the fixed-number bosonic coordinate cap. -/
theorem SectorSpectralTrial.lintegral_selectedHusimi_coordinate_norm_four_le (s : SectorSpectralTrial b v)
    (S : Finset Mode) (j : S) :
    (∫⁻ z, ENNReal.ofReal (‖z j‖ ^ 4) ∂s.selectedHusimiMeasure S) ≤
      ENNReal.ofReal (((b.particles : ℝ) + 2) * ((b.particles : ℝ) + 1)) := by
  let I := Function.support s.weight
  let : Countable I := s.weight_sum.summable.countable_support.to_subtype
  let Q (z : S → ℂ) := ENNReal.ofReal (‖z j‖ ^ 4)
  let D (i : I) := selectedHusimiVectorDensity b S (formEmbedding b v (s.state i))
  let w (i : I) := ENNReal.ofReal (s.weight i)
  let K := ENNReal.ofReal (((b.particles : ℝ) + 2) * ((b.particles : ℝ) + 1))
  have hQ : Measurable Q := ((continuous_apply j).norm.pow 4).measurable.ennreal_ofReal
  have hD (i : I) : Measurable (D i) := measurable_selectedHusimiVectorDensity b S _
  change (∫⁻ z, Q z ∂s.selectedHusimiMeasure S) ≤ K
  rw [SectorSpectralTrial.selectedHusimiMeasure, lintegral_withDensity_eq_lintegral_mul volume
    (s.measurable_selectedHusimiDensity S) hQ]
  have hRow (i : I) : (∫⁻ z, w i * (Q z * D i z)) ≤ w i * K := by
    rw [lintegral_const_mul'' (w i) (f := fun z ↦ Q z * D i z) (hQ.mul (hD i)).aemeasurable]
    apply mul_le_mul_right
    have h := lintegral_selectedHusimiVectorDensity_coordinate_four_le b S (formEmbedding b v (s.state i)) j
    have hNorm : ‖formEmbedding b v (s.state i)‖ = 1 := s.orthonormal_state.norm_eq_one i
    rw [hNorm, one_pow, ENNReal.ofReal_one, mul_one] at h
    exact h
  have hPoint (z : S → ℂ) : (s.selectedHusimiDensity S * Q) z = ∑' i : I, w i * (Q z * D i z) := by
    change s.selectedHusimiDensity S z * Q z = _
    rw [s.selectedHusimiDensity_eq_support, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro i
    change w i * D i z * Q z = w i * (Q z * D i z)
    rw [mul_assoc, mul_comm (D i z)]
  simp_rw [hPoint]
  rw [lintegral_tsum (f := fun i z ↦ w i * (Q z * D i z))
    (fun i ↦ (measurable_const.mul (hQ.mul (hD i))).aemeasurable)]
  have hW : (∑' i : I, w i) = 1 := by
    change (∑' i : Function.support s.weight, ENNReal.ofReal (s.weight i)) = 1
    rw [(Subtype.val_injective (p := fun i ↦ i ∈ Function.support s.weight)).tsum_eq
      (f := fun i ↦ ENNReal.ofReal (s.weight i)) (by
        intro i hi
        by_contra h
        have hz : s.weight i = 0 := by
          by_contra hn
          exact h ⟨⟨i, hn⟩, rfl⟩
        exact hi (by simp [hz])),
      ← ENNReal.ofReal_tsum_of_nonneg s.weight_nonneg s.weight_sum.summable,
      s.weight_sum.tsum_eq, ENNReal.ofReal_one]
  calc
    _ ≤ ∑' i : I, w i * K := ENNReal.tsum_le_tsum hRow
    _ = _ := by rw [ENNReal.tsum_mul_right, hW, one_mul]

/-- The fourth moment of each measured coordinate is genuinely Bochner integrable. -/
theorem SectorSpectralTrial.integrable_selectedHusimi_coordinate_norm_four
    (s : SectorSpectralTrial b v) (S : Finset Mode) (j : S) :
    Integrable (fun z ↦ ‖z j‖ ^ 4) (s.selectedHusimiMeasure S) := by
  refine (lintegral_ofReal_ne_top_iff_integrable ((continuous_apply j).norm.pow 4).measurable.aestronglyMeasurable
    (Eventually.of_forall (fun _ ↦ pow_nonneg (norm_nonneg _) _))).1 ?_
  exact ((s.lintegral_selectedHusimi_coordinate_norm_four_le S j).trans_lt ENNReal.ofReal_lt_top).ne

end
end BoseEinstein


