import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Scale selection for the condensate lower bound

Sections 7–11 first take the thermodynamic limit, then the dilute limit at
fixed nominal fine side, then send the nominal fine side to infinity. The
marking density and the duration factor stay fixed through those limits.
-/

namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- The two levels at which the recursive grid is rounded in Section 10. -/
structure RoundedCondensateMesh (B L rNom S : ℝ) where
  coarseLevel : ℕ
  fineLevel : ℕ
  coarseSide : ℝ
  fineSide : ℝ
  coarseSide_mem : coarseSide ∈ Ico L (B * L)
  fineSide_mem : fineSide ∈ Ico rNom (B * rNom)
  coarse_tiling : S = B ^ coarseLevel * coarseSide
  fine_tiling : coarseSide = B ^ fineLevel * fineSide

private theorem exists_mul_pow_interval {B a x : ℝ}
    (hB : 1 < B) (ha : 0 < a) (hax : a ≤ x) :
    ∃ j : ℕ, a * B ^ j ≤ x ∧ x < a * B ^ (j + 1) := by
  classical
  have hbase : 0 ≤ B := by linarith
  have hBernoulli (n : ℕ) : 1 + (n : ℝ) * (B - 1) ≤ B ^ n := by
    induction n with
    | zero => norm_num
    | succ n hn =>
      rw [pow_succ, Nat.cast_succ]
      have hm := mul_le_mul_of_nonneg_right hn hbase
      have hsq := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (B - 1))
      nlinarith only [hm, hsq]
  obtain ⟨n, hn⟩ := exists_nat_gt (x / (a * (B - 1)))
  have hpos : 0 < a * (B - 1) := mul_pos ha (sub_pos.mpr hB)
  have hlarge : ∃ k : ℕ, x < a * B ^ k := by
    refine ⟨n, ?_⟩
    have hn' := (div_lt_iff₀ hpos).mp hn
    have hm := mul_le_mul_of_nonneg_left (hBernoulli n) ha.le
    linarith only [hn', hm, ha]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, Nat.find hlarge = j + 1 := by
    cases h : Nat.find hlarge with
    | zero =>
      have hspec := Nat.find_spec hlarge
      rw [h, pow_zero, mul_one] at hspec
      exact (not_lt_of_ge hax hspec).elim
    | succ j => exact ⟨j, rfl⟩
  refine ⟨j, le_of_not_gt (Nat.find_min hlarge (by omega)), ?_⟩
  exact hj ▸ Nat.find_spec hlarge

/-- Round each subdivision down to the largest admissible power of the
branching base. The fine side bounds hold uniformly in the side of the box. -/
theorem exists_roundedCondensateMesh {B L rNom S : ℝ}
    (hB : 1 < B) (hr : 0 < rNom) (hrL : rNom ≤ L) (hLS : L ≤ S) :
    Nonempty (RoundedCondensateMesh B L rNom S) := by
  have hL := hr.trans_le hrL
  have hBp : 0 < B := by linarith
  obtain ⟨jHi, hLo, hHi⟩ := exists_mul_pow_interval hB hL hLS
  let H := S / B ^ jHi
  have hPHi := pow_pos hBp jHi
  have hLH : L ≤ H := (le_div_iff₀ hPHi).2 hLo
  have hH : H < B * L := by
    apply (div_lt_iff₀ hPHi).2
    calc
      S < L * B ^ (jHi + 1) := hHi
      _ = B * L * B ^ jHi := by rw [pow_succ]; ring
  obtain ⟨j, hLo', hHi'⟩ := exists_mul_pow_interval hB hr (hrL.trans hLH)
  let r := H / B ^ j
  have hP := pow_pos hBp j
  have hrr : rNom ≤ r := (le_div_iff₀ hP).2 hLo'
  have hrB : r < B * rNom := by
    apply (div_lt_iff₀ hP).2
    calc
      H < rNom * B ^ (j + 1) := hHi'
      _ = B * rNom * B ^ j := by rw [pow_succ]; ring
  exact ⟨⟨jHi, j, H, r, ⟨hLH, hH⟩, ⟨hrr, hrB⟩,
    by dsimp [H]; field_simp, by dsimp [r]; field_simp⟩⟩

theorem RoundedCondensateMesh.tiling {B L rNom S : ℝ}
    (m : RoundedCondensateMesh B L rNom S) :
    S = B ^ (m.fineLevel + m.coarseLevel) * m.fineSide := by
  calc
    S = B ^ m.coarseLevel * m.coarseSide := m.coarse_tiling
    _ = B ^ m.coarseLevel * (B ^ m.fineLevel * m.fineSide) := by rw [← m.fine_tiling]
    _ = B ^ (m.fineLevel + m.coarseLevel) * m.fineSide := by rw [pow_add]; ring

/-- At fixed nominal side, the same-site fraction is small uniformly in every
rounding allowed by the subdivision. -/
theorem eventually_condensate_sameSite_fraction_lt {α : Type*} {F : Filter α}
    {S : α → ℝ} (hS : Tendsto S F atTop) {B rNom ε : ℝ}
    (hB : 1 < B) (hr : 0 < rNom) (hε : 0 < ε) :
    ∀ᶠ x in F, ∀ r ∈ Ico rNom (B * rNom), 0 ≤ (r / S x) ^ 3 ∧ (r / S x) ^ 3 < ε := by
  have hR : 0 < B * rNom := mul_pos (by linarith) hr
  have hc : 0 < min 1 (ε / 2) := lt_min zero_lt_one (half_pos hε)
  filter_upwards [(tendsto_atTop.1 hS) (B * rNom / min 1 (ε / 2))] with x hx
  have hx₀ : 0 < S x := (div_pos hR hc).trans_le hx
  intro r hrr
  have hz : 0 ≤ r / S x := div_nonneg (hr.le.trans hrr.1) hx₀.le
  have hz' : r / S x ≤ min 1 (ε / 2) := by
    have hprod := (div_le_iff₀ hc).1 hx
    exact (div_le_iff₀ hx₀).2 (by linarith [hrr.2])
  constructor
  · positivity
  · have hle := hz'.trans (min_le_left _ _)
    have hsq := mul_le_mul_of_nonneg_left hle hz
    have hcub := mul_le_mul_of_nonneg_left hsq hz
    have hhalf := hz'.trans (min_le_right _ _)
    nlinarith only [hsq, hcub, hhalf, hε]

/-- For positive `t`, the Section 11 boundary width is `t^(1/4)`. -/
def condensateTerminalMargin (t : ℝ) : ℝ := Real.sqrt (Real.sqrt t)

theorem condensateTerminalMargin_eq_rpow {t : ℝ} (ht : 0 ≤ t) :
    condensateTerminalMargin t = t ^ (1 / 4 : ℝ) := by
  rw [condensateTerminalMargin, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
  norm_num

theorem condensateTerminalMargin_sq_div {t : ℝ} (ht : 0 < t) :
    condensateTerminalMargin t ^ 2 / t = 1 / Real.sqrt t := by
  rw [condensateTerminalMargin, Real.sq_sqrt (Real.sqrt_nonneg _)]
  exact (div_eq_div_iff ht.ne' (Real.sqrt_pos.2 ht).ne').2 (by
    rw [Real.mul_self_sqrt ht.le, one_mul])

/-- A convenient elementary bound on the exponential term in the terminal
intensity estimate. -/
theorem condensate_terminal_exponential_le {t c : ℝ}
    (ht : 0 < t) (hc : 0 < c) : Real.exp (-c / Real.sqrt t) ≤ Real.sqrt t / c := by
  have hs := Real.sqrt_pos.2 ht
  have hExp := Real.add_one_le_exp (c / Real.sqrt t)
  have hInv := one_div_le_one_div_of_le (div_pos hc hs) (by linarith [hExp] :
    c / Real.sqrt t ≤ Real.exp (c / Real.sqrt t))
  rw [neg_div, Real.exp_neg, ← one_div]
  rwa [one_div_div] at hInv

/-- The losses from the boundary margin, omitted same-site pairs and terminal
kernel comparison are additive at the level of an absolute error. -/
theorem condensate_coverage_lower {e E w q d : ℝ}
    (he : e ≤ 1) (hE : 0 ≤ E) (hw : w ∈ Icc (0 : ℝ) (1 / 8))
    (hq : q ∈ Icc (0 : ℝ) 1) (hd : 0 ≤ d) :
    e - (12 * w + q + d + E) ≤ (1 - 2 * w) ^ 6 * (1 - q) / (1 + d) * (e - E) := by
  have hw₀ : 0 ≤ 1 - 2 * w := by linarith [hw.2]
  have hw₁ : 1 - 2 * w ≤ 1 := by linarith [hw.1]
  have hBernoulli (n : ℕ) : 1 - (n : ℝ) * (2 * w) ≤ (1 - 2 * w) ^ n := by
    induction n with
    | zero => norm_num
    | succ n hn =>
      rw [pow_succ, Nat.cast_succ]
      have hm := mul_le_mul_of_nonneg_right hn hw₀
      have hsq := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (2 * w))
      nlinarith only [hm, hsq]
  have hPow : 1 - 12 * w ≤ (1 - 2 * w) ^ 6 := by
    have hn := hBernoulli 6
    norm_num at hn
    linarith only [hn]
  have hPow₀ : 0 ≤ (1 - 2 * w) ^ 6 := pow_nonneg hw₀ _
  have hPow₁ := pow_le_one₀ hw₀ hw₁ (n := 6)
  have hNum₀ : 0 ≤ (1 - 2 * w) ^ 6 * (1 - q) :=
    mul_nonneg hPow₀ (sub_nonneg.mpr hq.2)
  have hNum₁ : (1 - 2 * w) ^ 6 * (1 - q) ≤ 1 :=
    (mul_le_of_le_one_right hPow₀ (by linarith [hq.1])).trans hPow₁
  let f := (1 - 2 * w) ^ 6 * (1 - q) / (1 + d)
  have hden : 0 < 1 + d := by linarith
  have hf₀ : 0 ≤ f := div_nonneg hNum₀ hden.le
  have hf₁ : f ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have hf : 1 - f ≤ 12 * w + q + d := by
    have hEq := (div_mul_cancel₀ ((1 - 2 * w) ^ 6 * (1 - q)) hden.ne')
    change f * (1 + d) = _ at hEq
    have hMul := mul_le_mul_of_nonneg_right hPow₁ hq.1
    have hDiv := mul_le_mul_of_nonneg_right hf₁ hd
    linarith only [hEq, hPow, hMul, hDiv]
  have hprod := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hf₁)
  have hErr := mul_le_mul_of_nonneg_right hf₁ hE
  change e - _ ≤ f * (e - E)
  linarith only [hprod, hErr, hf]

/-- The order of the large count cutoff, fine side, dilute parameter and box
limit, with uniformity in the actual rounded side. The dilute filter may be
`atTop` along a sequence or the right-hand filter at zero. -/
def CondensateScalesEventually {ι α : Type*} (F : Filter ι) (therm : ι → Filter α)
    (B : ℝ) (P : ℕ → ℝ → ι → α → ℝ → Prop) : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ᶠ rNom : ℝ in atTop, ∀ᶠ i in F, ∀ᶠ x in therm i,
    ∀ r ∈ Ico rNom (B * rNom), P M rNom i x r

/-- Choose `η`, then `t₀`, within arbitrary positive tolerances. The kernel
oscillation error is an input that vanishes with `t₀`. -/
theorem exists_condensate_outer_parameters {C c ηMax ε : ℝ} {d tMax : ℝ → ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hηMax : 0 < ηMax) (hε : 0 < ε)
    (htMax : ∀ η ∈ Ioo (0 : ℝ) ηMax, 0 < tMax η)
    (hd : Tendsto d (𝓝[>] 0) (𝓝 0)) :
    ∃ η ∈ Ioo (0 : ℝ) ηMax, ∃ t ∈ Ioo (0 : ℝ) (tMax η),
      condensateTerminalMargin t < 1 / 8 ∧
        12 * condensateTerminalMargin t + d t + C * (η + Real.exp (-c / Real.sqrt t)) < ε := by
  let η := min (ηMax / 2) (ε / (4 * (C + 1)))
  have hη : η ∈ Ioo (0 : ℝ) ηMax :=
    ⟨lt_min (half_pos hηMax) (by positivity),
      (min_le_left _ _).trans_lt (by linarith)⟩
  have hηsmall : C * η ≤ ε / 4 := by
    have hηle : η ≤ ε / (4 * (C + 1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).1 hηle
    linarith only [hmul, hη.1]
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
  have hw : Tendsto condensateTerminalMargin (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    change Tendsto (fun t ↦ Real.sqrt (Real.sqrt t)) (𝓝[>] (0 : ℝ)) (𝓝 0)
    exact (show Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 0) by
      simpa only [ContinuousAt, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).comp hsqrt
  have hbound : Tendsto (fun t ↦ 12 * condensateTerminalMargin t + d t + C * (Real.sqrt t / c))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((hw.const_mul 12).add hd).add ((hsqrt.div_const c).const_mul C)
  have hsmall := (tendsto_order.1 hbound).2 _ (half_pos hε)
  have hwsmall := (tendsto_order.1 hw).2 _ (by norm_num : (0 : ℝ) < 1 / 8)
  have htsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < tMax η :=
    (tendsto_order.1 (tendsto_id.mono_left nhdsWithin_le_nhds)).2 _ (htMax η hη)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, hp, ht, hw, hεt⟩ := (hpos.and (htsmall.and (hwsmall.and hsmall))).exists
  refine ⟨η, hη, t, ⟨hp, ht⟩, hw, ?_⟩
  have hExp := mul_le_mul_of_nonneg_left (condensate_terminal_exponential_le hp hc) hC
  linarith only [hεt, hηsmall, hExp, hε]

/-- Assemble the terminal-cube comparison once its analytic bounds have been
proved. The margin and intensity errors are fixed before taking the limits
that make the uniform remainder and the same-site fraction small. -/
theorem eventually_condensate_lower_of_indexed_scales {ι α : Type*} {F : Filter ι}
    {therm : ι → Filter α} {B C c ηMax : ℝ} {L : ι → ℝ} {S : ι → α → ℝ}
    {e : ι → ℝ} {f : ι → α → ℝ} {d tMax : ℝ → ℝ}
    (hB : 1 < B) (hC : 0 ≤ C) (hc : 0 < c) (hηMax : 0 < ηMax)
    (hL : Tendsto L F atTop) (hS : ∀ i, Tendsto (S i) (therm i) atTop)
    (he : ∀ i, e i ≤ 1) (hd₀ : ∀ t > 0, 0 ≤ d t)
    (htMax : ∀ η ∈ Ioo (0 : ℝ) ηMax, 0 < tMax η)
    (hd : Tendsto d (𝓝[>] 0) (𝓝 0))
    (R : ℝ → ℝ → ℕ → ℝ → ι → α → ℝ → ℝ)
    (hRem : ∀ η ∈ Ioo (0 : ℝ) ηMax, ∀ t ∈ Ioo (0 : ℝ) (tMax η), ∀ ζ > 0,
      CondensateScalesEventually F therm B fun M rNom i x r ↦ R η t M rNom i x r ∈ Ico 0 ζ)
    (hCompare : ∀ η ∈ Ioo (0 : ℝ) ηMax, ∀ t ∈ Ioo (0 : ℝ) (tMax η),
      condensateTerminalMargin t < 1 / 8 →
      ∀ᶠ M : ℕ in atTop, ∀ᶠ rNom : ℝ in atTop, ∀ᶠ i in F, ∀ᶠ x in therm i,
        ∀ m : RoundedCondensateMesh B (L i) rNom (S i x),
          (1 - 2 * condensateTerminalMargin t) ^ 6 * (1 - (m.fineSide / S i x) ^ 3) /
            (1 + d t) * (e i - (C * (η + Real.exp (-c / Real.sqrt t)) + R η t M rNom i x m.fineSide)) ≤ f i x) :
    ∀ ε > 0, ∀ᶠ i in F, ∀ᶠ x in therm i, e i - ε ≤ f i x := by
  intro ε hε
  obtain ⟨η, hη, t, ht, hw, hError⟩ :=
    exists_condensate_outer_parameters hC hc hηMax (half_pos hε) htMax hd
  have hquarter : 0 < ε / 4 := by positivity
  have hRem' := hRem η hη t ht (ε / 4) hquarter
  unfold CondensateScalesEventually at hRem'
  obtain ⟨M, hMRem, hMCompare⟩ := (hRem'.and (hCompare η hη t ht hw)).exists
  obtain ⟨rNom, hrNom, hRRem, hRCompare⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hMRem.and hMCompare)).exists
  filter_upwards [hRRem, hRCompare, (tendsto_atTop.1 hL) rNom] with i hIRem hICompare hLi
  filter_upwards [hIRem, hICompare, (tendsto_atTop.1 (hS i)) (L i),
    eventually_condensate_sameSite_fraction_lt (hS i) hB hrNom (lt_min zero_lt_one hquarter)]
    with x hxRem hxCompare hSi hSame
  obtain ⟨m⟩ := exists_roundedCondensateMesh hB hrNom hLi hSi
  obtain ⟨hq₀, hq⟩ := hSame m.fineSide m.fineSide_mem
  obtain ⟨hR₀, hR⟩ := hxRem m.fineSide m.fineSide_mem
  have hE : 0 ≤ C * (η + Real.exp (-c / Real.sqrt t)) + R η t M rNom i x m.fineSide :=
    add_nonneg (mul_nonneg hC (add_nonneg hη.1.le (Real.exp_pos _).le)) hR₀
  have hw' : condensateTerminalMargin t ∈ Icc 0 (1 / 8) := ⟨Real.sqrt_nonneg _, hw.le⟩
  have hCover := condensate_coverage_lower (he i) hE hw'
    ⟨hq₀, (hq.trans_le (min_le_left _ _)).le⟩ (hd₀ t ht.1)
  refine le_trans ?_ (hCover.trans (hxCompare m))
  linarith only [hError, hq.trans_le (min_le_right _ _), hR]

theorem eventually_condensate_lower_of_scales {ι α : Type*} {F : Filter ι}
    {therm : ι → Filter α} {B C c ηMax : ℝ} {L : ι → ℝ} {S : α → ℝ}
    {e : ι → ℝ} {f : ι → α → ℝ} {d tMax : ℝ → ℝ}
    (hB : 1 < B) (hC : 0 ≤ C) (hc : 0 < c) (hηMax : 0 < ηMax)
    (hL : Tendsto L F atTop) (hS : ∀ i, Tendsto S (therm i) atTop)
    (he : ∀ i, e i ≤ 1) (hd₀ : ∀ t > 0, 0 ≤ d t)
    (htMax : ∀ η ∈ Ioo (0 : ℝ) ηMax, 0 < tMax η)
    (hd : Tendsto d (𝓝[>] 0) (𝓝 0))
    (R : ℝ → ℝ → ℕ → ℝ → ι → α → ℝ → ℝ)
    (hRem : ∀ η ∈ Ioo (0 : ℝ) ηMax, ∀ t ∈ Ioo (0 : ℝ) (tMax η), ∀ ζ > 0,
      CondensateScalesEventually F therm B fun M rNom i x r ↦ R η t M rNom i x r ∈ Ico 0 ζ)
    (hCompare : ∀ η ∈ Ioo (0 : ℝ) ηMax, ∀ t ∈ Ioo (0 : ℝ) (tMax η),
      ∀ᶠ M : ℕ in atTop, ∀ᶠ rNom : ℝ in atTop, ∀ᶠ i in F, ∀ᶠ x in therm i,
        ∀ m : RoundedCondensateMesh B (L i) rNom (S x),
          (1 - 2 * condensateTerminalMargin t) ^ 6 * (1 - (m.fineSide / S x) ^ 3) /
            (1 + d t) * (e i - (C * (η + Real.exp (-c / Real.sqrt t)) + R η t M rNom i x m.fineSide)) ≤ f i x) :
    ∀ ε > 0, ∀ᶠ i in F, ∀ᶠ x in therm i, e i - ε ≤ f i x :=
  eventually_condensate_lower_of_indexed_scales (S := fun _ ↦ S) hB hC hc hηMax hL hS he hd₀
    htMax hd R hRem (fun η hη t ht _ ↦ hCompare η hη t ht)

end
end BoseEinstein
