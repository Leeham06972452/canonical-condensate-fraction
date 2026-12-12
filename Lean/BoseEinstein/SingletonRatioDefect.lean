import BoseEinstein.SingletonRatioIdentities
import BoseEinstein.SingletonMassDeletion

/-!
# The adjacent-sector defect for bounded interactions
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem inv_integral_le_integral_inv_of_pos {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {F : P → ℝ} (hF : ∀ p, 0 < F p)
    (hFI : Integrable F μ) (hFInv : Integrable (fun p ↦ (F p)⁻¹) μ)
    (hA : 0 < ∫ p, F p ∂μ) :
    (∫ p, F p ∂μ)⁻¹ ≤ ∫ p, (F p)⁻¹ ∂μ := by
  let a := ∫ p, F p ∂μ
  have ha : 0 < a := hA
  have hT (p : P) : 2 * a⁻¹ - (a ^ 2)⁻¹ * F p ≤ (F p)⁻¹ := by
    rw [← one_div (F p)]
    apply (le_div_iff₀ (hF p)).mpr
    field_simp
    nlinarith [sq_nonneg (a - F p)]
  have hI : Integrable (fun p ↦ 2 * a⁻¹ - (a ^ 2)⁻¹ * F p) μ :=
    (integrable_const _).sub (hFI.const_mul _)
  have hInt := integral_mono hI hFInv hT
  have hMul : (∫ p, (a ^ 2)⁻¹ * F p ∂μ) = (a ^ 2)⁻¹ * a := integral_const_mul _ _
  rw [integral_sub (integrable_const _) (hFI.const_mul _), hMul, integral_const, probReal_univ, one_smul] at hInt
  have hEq : 2 * a⁻¹ - (a ^ 2)⁻¹ * a = a⁻¹ := by field_simp; ring
  rw [hEq] at hInt
  exact hInt

private theorem inv_le_inv_add_of_sub_le {x y s K : ℝ} (hs : 0 < s) (hx : s ≤ x)
    (hy : s ≤ y) (hK : 0 ≤ K) (hd : y - x ≤ K) : x⁻¹ ≤ y⁻¹ + K / s ^ 2 := by
  have hx₀ := hs.trans_le hx
  have hy₀ := hs.trans_le hy
  have hD : s ^ 2 ≤ x * y := by rw [sq]; exact mul_le_mul hx hy hs.le hx₀.le
  calc
    x⁻¹ = y⁻¹ + (y - x) / (x * y) := by field_simp; ring
    _ ≤ y⁻¹ + K / (x * y) := add_le_add le_rfl (div_le_div_of_nonneg_right hd (by positivity))
    _ ≤ y⁻¹ + K / s ^ 2 := add_le_add le_rfl (div_le_div_of_nonneg_left hK (sq_pos_of_pos hs) hD)

private theorem singletonDeletionSum_add (b : Box) (m : ℕ)
    (Φ Ψ : CanonicalLoopSample (b.withParticles m) × LoopPathSample (b.withParticles 1) → ℝ≥0∞)
    (p : CanonicalLoopSample (b.withParticles (m + 1))) :
    singletonDeletionSum b m (fun q ↦ Φ q + Ψ q) p =
      singletonDeletionSum b m Φ p + singletonDeletionSum b m Ψ p := by
  simp only [singletonDeletionSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro τ _
  split_ifs <;> simp

set_option maxHeartbeats 900000 in
private theorem reciprocal_singletonMassDivCount_pointwise (b : Box) (w : BoundedRepulsion)
    {t D c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (m : ℕ) (hm : (m + 1 : ℝ) ≤ D * b.volume)
    (p : CanonicalLoopSample (b.withParticles (m + 1)))
    (hx : c * b.volume ≤ singletonInsertionMass (b.withParticles (m + 1)) w t p)
    (hy : ∀ i τ, p.1 = adjoinSingletonPermutation i τ →
      c * b.volume ≤ singletonInsertionMass (b.withParticles m) w t (singletonDeletionMark b m i τ p.2).1)
    (hDel : ∀ i τ, p.1 = adjoinSingletonPermutation i τ →
      singletonInsertionMass (b.withParticles m) w t (singletonDeletionMark b m i τ p.2).1 -
        singletonInsertionMass (b.withParticles (m + 1)) w t p ≤ K) :
    ENNReal.ofReal ((singletonInsertionMass (b.withParticles (m + 1)) w t p /
      ((singletonCount p.1 : ℝ) + 1))⁻¹) ≤
      singletonDeletionSum b m (singletonDeletionReciprocal (b.withParticles m) w t) p +
        ENNReal.ofReal ((1 / c + D * K / c ^ 2) / b.volume) := by
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let n := singletonCount p.1
  let x := singletonInsertionMass B w t p
  let ε := K / (c * b.volume) ^ 2
  let Φ := singletonDeletionReciprocal A w t
  let Fun := CanonicalLoopSample A × LoopPathSample (b.withParticles 1)
  have hs : 0 < c * b.volume := mul_pos hc b.volume_pos
  have hx₀ : 0 < x := hs.trans_le hx
  have hε : 0 ≤ ε := div_nonneg hK (sq_nonneg _)
  have hn : (n : ℝ) ≤ D * b.volume := by
    apply le_trans _ hm
    exact_mod_cast singletonCount_le p.1
  have hInv : x⁻¹ ≤ (c * b.volume)⁻¹ := inv_anti₀ hs hx
  have hErr : (n : ℝ) * ε + x⁻¹ ≤ (1 / c + D * K / c ^ 2) / b.volume := by
    calc
      _ ≤ D * b.volume * ε + (c * b.volume)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_right hn hε) hInv
      _ = _ := by dsimp only [ε]; field_simp [hc.ne', b.volume_pos.ne']; ring
  have h := singletonDeletionSum_mono_on_marks b m
    (Φ := fun _ : Fun ↦ ENNReal.ofReal x⁻¹) (Ψ := fun q ↦ Φ q + ENNReal.ofReal ε) p
    (fun i τ hp ↦ by
      let y := singletonInsertionMass A w t (singletonDeletionMark b m i τ p.2).1
      have hy₀ : 0 < y := hs.trans_le (hy i τ hp)
      change ENNReal.ofReal x⁻¹ ≤ ENNReal.ofReal y⁻¹ + ENNReal.ofReal ε
      rw [← ENNReal.ofReal_add (inv_nonneg.mpr hy₀.le) hε]
      exact ENNReal.ofReal_le_ofReal (inv_le_inv_add_of_sub_le hs hx (hy i τ hp) hK (hDel i τ hp)))
  have hL := singletonDeletionSum_eq_count_mul b m (Φ := fun _ : Fun ↦ ENNReal.ofReal x⁻¹)
    p _ (fun _ _ _ ↦ rfl)
  have hR := singletonDeletionSum_eq_count_mul b m (Φ := fun _ : Fun ↦ ENNReal.ofReal ε)
    p _ (fun _ _ _ ↦ rfl)
  rw [singletonDeletionSum_add, hL, hR] at h
  change ENNReal.ofReal ((x / ((n : ℝ) + 1))⁻¹) ≤ _
  calc
    _ = (n : ℝ≥0∞) * ENNReal.ofReal x⁻¹ + ENNReal.ofReal x⁻¹ := by
      rw [inv_div, div_eq_mul_inv, add_mul, one_mul, ENNReal.ofReal_add (by positivity) (inv_nonneg.mpr hx₀.le),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ singletonDeletionSum b m Φ p + (n : ℝ≥0∞) * ENNReal.ofReal ε + ENNReal.ofReal x⁻¹ :=
      add_le_add h le_rfl
    _ = singletonDeletionSum b m Φ p + ENNReal.ofReal ((n : ℝ) * ε + x⁻¹) := by
      rw [add_assoc, ENNReal.ofReal_add (by positivity) (inv_nonneg.mpr hx₀.le),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := add_le_add le_rfl (ENNReal.ofReal_le_ofReal hErr)

set_option maxHeartbeats 950000 in
/-- The positive defect of the adjacent partition ratio is at most a constant over volume. -/
theorem exists_boundedAdjacentPartitionRatio_defect (w : BoundedRepulsion)
    (T : Temperature) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C > (0 : ℝ), ∀ (b : Box), 1 ≤ b.side.val → ∀ m : ℕ, (m + 1 : ℝ) ≤ D * b.volume →
      boundedAdjacentPartitionRatio b w T (m + 1) ≤
        boundedAdjacentPartitionRatio b w T m + C / b.volume := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  obtain ⟨c, H, hc, _, hMass⟩ := exists_singletonInsertionMass_bounds w ht hD
  obtain ⟨U, hU, hFree⟩ := exists_freeSingletonLoopMeasure_univ_upper ht
  let K := 2 * t * U * w.integralValue
  have hK : 0 ≤ K := mul_nonneg (by positivity) w.integralValue_nonneg
  let C := 1 / c + D * K / c ^ 2
  have hC : 0 < C := add_pos_of_pos_of_nonneg (by positivity)
    (div_nonneg (mul_nonneg hD hK) (sq_nonneg _))
  refine ⟨C, hC, ?_⟩
  intro b hL m hm
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let V := b.volume
  let μ := canonicalLoopMeasure B (.bounded w) T
  let _ := isProbabilityMeasure_canonicalLoopMeasure B (.bounded w) T (boundedPartitionFunction_pos B w T)
  let P := CanonicalLoopSample B
  let Φ := singletonDeletionReciprocal A w t
  let J (p : P) := singletonDeletionSum b m Φ p
  let F (p : P) := singletonInsertionMass B w t p / ((singletonCount p.1 : ℝ) + 1)
  let Q := (freeSingletonLoopMeasure b t univ).toReal
  have hQ₀ : 0 ≤ Q := ENNReal.toReal_nonneg
  have hAρ : (A.particles : ℝ) ≤ D * A.volume := by
    change (m : ℝ) ≤ D * b.volume
    linarith
  have hBρ : (B.particles : ℝ) ≤ D * B.volume := by
    change ((m + 1 : ℕ) : ℝ) ≤ D * b.volume
    rw [Nat.cast_add, Nat.cast_one]
    exact hm
  have hs : 0 < c * V := mul_pos hc b.volume_pos
  let d := c * V / ((m : ℝ) + 2)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hF₁ (p : P) : d ≤ F p := by
    have hn : (singletonCount p.1 : ℝ) + 1 ≤ (m : ℝ) + 2 := by
      have h := singletonCount_le p.1
      have h' : (singletonCount p.1 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast h
      linarith
    calc
      _ ≤ (c * V) / ((singletonCount p.1 : ℝ) + 1) :=
        div_le_div_of_nonneg_left hs.le (by positivity) hn
      _ ≤ _ := div_le_div_of_nonneg_right (hMass B hL hBρ p).1 (by positivity)
  have hF₂ (p : P) : F p ≤ Q := by
    have hX := singletonInsertionMass_pos B w ht p
    exact (div_le_self hX.le (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
      (singletonInsertionMass_le_freeMass B w ht p)
  have hF₀ (p : P) : 0 < F p := hd.trans_le (hF₁ p)
  have hFm : Measurable F := measurable_singletonMassDivCount B w t
  have hFI : Integrable F μ :=
    (integrable_const Q).mono' hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p ↦ by rw [Real.norm_of_nonneg (hF₀ p).le]; exact hF₂ p))
  have hQI : Integrable (fun p ↦ (F p)⁻¹) μ :=
    (integrable_const d⁻¹).mono' hFm.inv.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p ↦ by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hF₀ p).le)]
        exact inv_anti₀ hd (hF₁ p)))
  have hMean : 0 < ∫ p, F p ∂μ := by
    apply hd.trans_le
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const d) hFI hF₁
  have hInv : boundedAdjacentPartitionRatio b w T (m + 1) ≤ ∫ p, (F p)⁻¹ ∂μ := by
    have h := integral_singletonMassDivCount_le_inverse_partitionRatio b w T (m + 1)
    exact (by simpa only [inv_inv] using inv_anti₀ hMean h :
      boundedAdjacentPartitionRatio b w T (m + 1) ≤ (∫ p, F p ∂μ)⁻¹).trans
        (inv_integral_le_integral_inv_of_pos hF₀ hFI hQI hMean)
  refine hInv.trans ?_
  have hMark (p : P) (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
      (hp : p.1 = adjoinSingletonPermutation i τ) :
      singletonInsertionMass A w t (singletonDeletionMark b m i τ p.2).1 -
        singletonInsertionMass B w t p ≤ K := by
    let e := singletonLabelSplit i
    have hb (j : Fin m) : p.1 (e (.inl j)) = e (.inl (τ j)) :=
      hp ▸ adjoinSingletonPermutation_bath i τ j
    have he : p.1 (e (.inr 0)) = e (.inr 0) := by
      rw [hp]
      simp only [e, singletonLabelSplit_inr, adjoinSingletonPermutation_fixed]
    have h := (singletonInsertionMass_split_difference B w ht e p.1 τ hb he p.2).2
    refine h.trans ?_
    change Q * (2 * t * w.integralValue / V) ≤ K
    calc
      _ ≤ U * V * (2 * t * w.integralValue / V) :=
        mul_le_mul_of_nonneg_right (hFree b hL)
          (div_nonneg (mul_nonneg (by positivity) w.integralValue_nonneg) b.volume_pos.le)
      _ = _ := by
        have hVne : V ≠ 0 := b.volume_pos.ne'
        dsimp only [K]
        field_simp [hVne]
  have hP (p : P) : ENNReal.ofReal ((F p)⁻¹) ≤ J p + ENNReal.ofReal (C / V) :=
    reciprocal_singletonMassDivCount_pointwise b w hc hK m hm p (hMass B hL hBρ p).1
      (fun i τ _ ↦ (hMass A hL hAρ (singletonDeletionMark b m i τ p.2).1).1) (hMark p)
  have hJ := boundedAdjacentPartitionRatio_eq_deletionExpectation b w T m
  change boundedAdjacentPartitionRatio b w T m = (∫⁻ p, J p ∂μ).toReal at hJ
  have hJfin : (∫⁻ p, J p ∂μ) ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hJ
    exact (boundedAdjacentPartitionRatio_pos b w T m).ne' hJ
  have hE := lintegral_mono (μ := μ) hP
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    ← ofReal_integral_eq_lintegral_ofReal hQI (Filter.Eventually.of_forall (fun p ↦ inv_nonneg.mpr (hF₀ p).le))] at hE
  have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hJfin, ENNReal.ofReal_ne_top⟩) hE
  rw [ENNReal.toReal_add hJfin ENNReal.ofReal_ne_top, ← hJ,
    ENNReal.toReal_ofReal (div_nonneg hC.le b.volume_pos.le),
    ENNReal.toReal_ofReal (integral_nonneg (fun p ↦ inv_nonneg.mpr (hF₀ p).le))] at hR
  exact hR

end
end BoseEinstein
