import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local count estimates supplied by exchange

The multiple-occupation estimate from the exchange comparison involves a
count on enlarged boxes. A finite maximum absorbs that count if the cell
size is chosen small enough. A separate counting inequality converts
multiple occupation on finer cells into a tail bound on their union.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

/-- The free-energy exchange balance with an auxiliary number coefficient
`a`. The upper-count argument uses `a = u`, while the lower-count argument
uses `a = -s`. The number-deficit contribution is absorbed by the input
excess once `μ ≥ s + e`. -/
theorem exchange_auxiliary_free_energy_le
    {F N j J Nin Nout Ndiscard Fin Fout Ain Aout Fdiscard μ s a e E dev
      sectorError entropyError cost saved : ℝ}
    (hj : j ≤ N) (he : 0 ≤ e) (hμ : s + e ≤ μ)
    (hExcess : Fin - F + μ * (N - j) ≤ E)
    (hSupport : F + s * (J - N) - e * sectorError - entropyError ≤ Fout)
    (hSector : sectorError ≤ N - j + dev) (hDev : |J - j| ≤ dev)
    (hNumber : J + Nout + Ndiscard = j + Nin)
    (hBalance : Fout + Aout + Fdiscard + saved ≤ Fin + Ain + cost) :
    (Aout + a * Nout) - (Ain + a * Nin) + saved ≤
      E + (|s + a| + e) * dev + entropyError + cost - (Fdiscard + a * Ndiscard) := by
  have hDeficit := mul_le_mul_of_nonneg_right hμ (sub_nonneg.mpr hj)
  have hError := mul_le_mul_of_nonneg_left hSector he
  have hSlope : -(s + a) * (J - j) ≤ |s + a| * dev := by
    calc
      _ ≤ |-(s + a) * (J - j)| := le_abs_self _
      _ = |s + a| * |J - j| := by rw [abs_mul, abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left hDev (abs_nonneg _)
  have hAuxNumber : a * Nout - a * Nin = a * (j - J - Ndiscard) := by
    rw [← mul_sub, show Nout - Nin = j - J - Ndiscard by linarith only [hNumber]]
  linarith only [hExcess, hSupport, hDeficit, hError, hSlope, hAuxNumber, hBalance]

/-- Absorb the enlarged-region term in a finite family whose positive
normalizing weights grow by at most the covering factor `L`. -/
theorem exchange_coarse_count {U : Type*} [Fintype U] (n w : U → ℝ) (enlarge : U → U)
    {C ε L : ℝ} (hn : ∀ i, 0 ≤ n i) (hw : ∀ i, 0 < w i) (hε : 0 ≤ ε)
    (hL : ε * L < 1) (hcover : ∀ i, w (enlarge i) ≤ L * w i)
    (hexchange : ∀ i, n i ≤ C * w i + ε * n (enlarge i)) (i : U) :
    n i ≤ (C / (1 - ε * L)) * w i := by
  classical
  let Q (a : U) := n a / w a
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ Q (⟨i, Finset.mem_univ i⟩)
  have hmax (b : U) : n b ≤ Q a * w b := (div_le_iff₀ (hw b)).1 (ha b (Finset.mem_univ b))
  have hQa : 0 ≤ Q a := div_nonneg (hn a) (hw a).le
  have hEnlarged : n (enlarge a) ≤ Q a * (L * w a) :=
    (hmax _).trans (mul_le_mul_of_nonneg_left (hcover a) hQa)
  have hAbsorb : Q a ≤ C + ε * L * Q a := by
    apply (div_le_iff₀ (hw a)).2
    linarith only [hexchange a, mul_le_mul_of_nonneg_left hEnlarged hε]
  have hBound : Q a ≤ C / (1 - ε * L) := by
    apply (le_div_iff₀ (sub_pos.mpr hL)).2
    linarith only [hAbsorb]
  exact (hmax i).trans (mul_le_mul_of_nonneg_right hBound (hw i).le)

/-- Each subcell with no multiple occupation contributes at most one.
Above twice that singleton capacity, the total count is bounded by
twice the count supplied by multiply occupied subcells. -/
theorem exchange_count_tail_le_two_multiple {J : Type*} (cells : Finset J) (n : J → ℕ)
    {M : ℕ} (hM : 2 * cells.card ≤ M) :
    (if M < ∑ c ∈ cells, n c then (∑ c ∈ cells, n c) else 0) ≤
      2 * (∑ c ∈ cells, if 2 ≤ n c then n c else 0) := by
  have hsplit : (∑ c ∈ cells, n c) ≤
      cells.card + (∑ c ∈ cells, if 2 ≤ n c then n c else 0) := by
    calc
      _ ≤ ∑ c ∈ cells, (1 + if 2 ≤ n c then n c else 0) := by
        apply Finset.sum_le_sum
        intro c _
        split <;> omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  split <;> omega

/-- The local comparison `eq:exch_multi` at side `l`, after inserting the
coarse estimate `u * n ≤ D * (H + E)`. Here `V = h K³` and `H = h K`. -/
theorem exchange_multiple_occupancy_scaled {q u H V l E n m C D B : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hu : 0 < u) (hH : 0 < H) (hV : 0 < V)
    (hl : 0 < l) (hl₁ : l ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hscale : u * V = H) (hE : q * E ≤ B * H) (hcoarse : u * n ≤ D * (H + E))
    (hexchange : (u / l ^ 3) * m ≤ C * (E + H / l + u * n)) :
    q / V * m ≤ C * ((1 + D) * B + 1 + D) * l ^ 2 := by
  have hBudget : q * (E + H / l + u * n) ≤ ((1 + D) * B + D) * H + H / l := by
    have hAux := mul_le_mul_of_nonneg_left hcoarse hq
    have hExcess := mul_le_mul_of_nonneg_left hE (by linarith only [hD] : 0 ≤ 1 + D)
    have hCount := mul_le_mul_of_nonneg_right hq₁ (mul_nonneg hD hH.le)
    have hThermal := mul_le_mul_of_nonneg_right hq₁ (div_nonneg hH.le hl.le)
    linarith only [hAux, hExcess, hCount, hThermal]
  have hCoefficient : 0 ≤ (1 + D) * B + D := by
    positivity
  have hPower : l ^ 3 ≤ l ^ 2 := by
    simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hl₁ (sq_nonneg l)
  calc
    q / V * m = (l ^ 3 / H) * (q * ((u / l ^ 3) * m)) := by
      rw [← hscale]
      field_simp [hu.ne', hV.ne', hl.ne']
    _ ≤ (l ^ 3 / H) * (q * (C * (E + H / l + u * n))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexchange hq) (by positivity)
    _ = C * ((l ^ 3 / H) * (q * (E + H / l + u * n))) := by ring
    _ ≤ C * ((l ^ 3 / H) * (((1 + D) * B + D) * H + H / l)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBudget (by positivity)) hC
    _ = C * (((1 + D) * B + D) * l ^ 3 + l ^ 2) := by
      field_simp [hH.ne', hl.ne']
    _ ≤ C * (((1 + D) * B + D) * l ^ 2 + l ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hPower hCoefficient) le_rfl) hC
    _ = C * ((1 + D) * B + 1 + D) * l ^ 2 := by ring

/-- The sharp free-energy difference at density one has exactly the
squared density error as its tangent-line remainder. A shell error `η`
controls the difference between `inputDensity` and `outputDensity`. -/
theorem exchange_fill_of_quadratic {inputDensity outputDensity b δ η ε : ℝ}
    (hδ : 0 < δ) (hb : b + δ ≤ 1)
    (hShell : |outputDensity - inputDensity| ≤ η) (hη : η ≤ δ / 4)
    (hExcess : (2 * outputDensity ^ 2 - (outputDensity - b) ^ 2) - (2 - (1 - b) ^ 2) -
      2 * (1 + b) * (outputDensity - 1) ≤ ε) (hε : ε ≤ (δ / 4) ^ 2) :
    b + δ / 2 ≤ inputDensity := by
  have hSquare : (outputDensity - 1) ^ 2 ≤ (δ / 4) ^ 2 := by
    linarith only [hExcess, hε]
  have hOutput : 1 - δ / 4 ≤ outputDensity := by
    by_contra h
    have hLt : outputDensity < 1 - δ / 4 := lt_of_not_ge h
    have hPositive : 0 < (1 - outputDensity - δ / 4) * (1 - outputDensity + δ / 4) := by
      exact mul_pos (by linarith only [hLt]) (by linarith only [hLt, hδ])
    linarith only [hPositive, hSquare]
  linarith only [hb, hOutput, (abs_le.mp hShell).2, hη]

end
end BoseEinstein
