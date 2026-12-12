import BoseEinstein.CountableQuantumLogMean

/-!
# Finite outcomes and countable quantum spectral overlaps
-/

namespace BoseEinstein

open private finite_measurement_complete_square from BoseEinstein.LocalQuantumMeasurementEntropy

noncomputable section

/-- A finite POVM can be compared to a countable quantum spectral overlap
array by preserving the linear moment and contracting the quadratic ones.
The array's logarithmic summability expresses finite relative spectral cost. -/
theorem measurement_relativeEntropy_le_of_summable_lift {X Y : Type*} [Fintype X]
    (p q : X → ℝ) (r s : Y → ℝ) (u : Y → ℂ) (lift : (X → ℝ) → Y → ℂ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < p x → 0 < q x)
    (hr : ∀ y, 0 ≤ r y) (hs : ∀ y, 0 < s y)
    (hW : Summable (fun y ↦ r y * Complex.normSq (u y)))
    (hLog : Summable (fun y ↦ r y * Complex.normSq (u y) * (Real.log (r y) - Real.log (s y))))
    (hMass : (∑ x, p x) = ∑' y, r y * Complex.normSq (u y))
    (hLinear : ∀ z : X → ℝ,
      Summable (fun y ↦ r y * (star (u y) * lift z y).re) ∧
        (∑ x, p x * z x) = ∑' y, r y * (star (u y) * lift z y).re)
    (hQuadratic : ∀ (z : X → ℝ) (t : ℝ), 0 < t →
      Summable (fun y ↦ (s y + t * r y) * Complex.normSq (lift z y)) ∧
        (∑' y, (s y + t * r y) * Complex.normSq (lift z y)) ≤
          ∑ x, (q x + t * p x) * z x ^ 2) :
    (∑ x, p x * (Real.log (p x) - Real.log (q x))) ≤
      ∑' y, r y * Complex.normSq (u y) * (Real.log (r y) - Real.log (s y)) := by
  classical
  let a x := if 0 < p x then q x / p x else 1
  let b y := if 0 < r y then s y / r y else 1
  let w y := r y * Complex.normSq (u y)
  have ha x : 0 < a x := by
    dsimp only [a]
    split_ifs with hx
    · exact div_pos (hq x hx) hx
    · exact zero_lt_one
  have hb y : 0 < b y := by
    dsimp only [b]
    split_ifs with hy
    · exact div_pos (hs y) hy
    · exact zero_lt_one
  have hw y : 0 ≤ w y := mul_nonneg (hr y) (Complex.normSq_nonneg _)
  have hRes (t : ℝ) (ht : 0 < t) :
      (∑ x, p x / (a x + t)) ≤ ∑' y, w y / (b y + t) := by
    let z x := p x / (q x + t * p x)
    have hx (x : X) : p x / (a x + t) =
        2 * (p x * z x) - (q x + t * p x) * z x ^ 2 := by
      by_cases hpos : 0 < p x
      · have hd : 0 < q x + t * p x := add_pos_of_pos_of_nonneg (hq x hpos) (mul_nonneg ht.le hpos.le)
        have he : a x + t = (q x + t * p x) / p x := by
          simp only [a, ite_eq_left hpos]
          field_simp [hpos.ne']
        rw [he]
        dsimp only [z]
        field_simp [hd.ne', hpos.ne']
        ring
      · have hz : p x = 0 := le_antisymm (le_of_not_gt hpos) (hp x)
        simp [z, hz]
    have hWSum : Summable (fun y ↦ w y / (b y + t)) :=
      (hW.div_const t).of_nonneg_of_le
        (fun y ↦ div_nonneg (hw y) (add_pos (hb y) ht).le)
        (fun y ↦ div_le_div_of_nonneg_left (hw y) ht (le_add_of_nonneg_left (hb y).le))
    obtain ⟨hL, hL'⟩ := hLinear z
    obtain ⟨hQ, hQ'⟩ := hQuadratic z t ht
    calc
      _ = 2 * (∑ x, p x * z x) - ∑ x, (q x + t * p x) * z x ^ 2 := by
        simp only [hx, Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ 2 * (∑' y, r y * (star (u y) * lift z y).re) -
          ∑' y, (s y + t * r y) * Complex.normSq (lift z y) := by
        rw [hL']
        exact sub_le_sub_left hQ' _
      _ = ∑' y, (2 * (r y * (star (u y) * lift z y).re) -
          (s y + t * r y) * Complex.normSq (lift z y)) := by
        rw [(hL.mul_left _).tsum_sub hQ, tsum_mul_left]
      _ ≤ _ := by
        refine ((hL.mul_left _).sub hQ).tsum_le_tsum (fun y ↦ ?_) hWSum
        by_cases hy : 0 < r y
        · simpa only [w, b, ite_eq_left hy] using
            finite_measurement_complete_square hy (hs y) ht.le (u y) (lift z y)
        · have hz : r y = 0 := le_antisymm (le_of_not_gt hy) (hr y)
          simpa only [w, hz, zero_mul, mul_zero, zero_div, add_zero, zero_sub, neg_nonpos] using
            mul_nonneg (hs y).le (Complex.normSq_nonneg (lift z y))
  have hTerm (y : Y) : -(w y * Real.log (b y)) =
      r y * Complex.normSq (u y) * (Real.log (r y) - Real.log (s y)) := by
    by_cases hy : 0 < r y
    · simp only [b, w, ite_eq_left hy, Real.log_div (hs y).ne' hy.ne']
      ring
    · have hz : r y = 0 := le_antisymm (le_of_not_gt hy) (hr y)
      simp [w, hz]
  have hLog' : Summable (fun y ↦ w y * Real.log (b y)) := by
    simpa only [← hTerm, neg_neg] using hLog.neg
  have h := neg_le_neg (log_mean_ge_of_summable_resolvent_le p w a b ha hb hw hW hLog' hMass hRes)
  rw [← Finset.sum_neg_distrib, ← tsum_neg] at h
  convert h using 1
  · refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    by_cases hx : 0 < p x
    · simp only [a, ite_eq_left hx, Real.log_div (hq x hx).ne' hx.ne']
      ring
    · have hz : p x = 0 := le_antisymm (le_of_not_gt hx) (hp x)
      simp [hz]
  · exact tsum_congr (fun y ↦ (hTerm y).symm)

end
end BoseEinstein
