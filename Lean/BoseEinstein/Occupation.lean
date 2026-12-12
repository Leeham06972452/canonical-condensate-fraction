import Mathlib

/-!
# Canonical occupation measurements

The joint plane-wave measurement from Section 1 and the reduction of its
supremum to two cutoffs in Section 12.
-/

namespace BoseEinstein

open scoped BigOperators

noncomputable section

/-- Side lengths of the periodic cube, in the physical units of the paper. -/
abbrev SideLength := {L : ℝ // 0 < L}

/-- Integer index of the momentum \(2\pi k/L\). -/
abbrev Mode := Fin 3 → ℤ

/-- A joint measurement outcome in the sector with exactly \(N\) particles. -/
structure Occupation (N : ℕ) where
  counts : Mode →₀ ℕ
  total : counts.sum (fun _ m ↦ m) = N

instance (N : ℕ) : MeasurableSpace (Occupation N) := ⊤

instance (N : ℕ) : DiscreteMeasurableSpace (Occupation N) := ⟨fun _ ↦ trivial⟩

/-- The Euclidean length of the corresponding physical momentum. -/
def momentumNorm (L : SideLength) (k : Mode) : ℝ :=
  Real.sqrt (∑ j : Fin 3, ((2 * Real.pi / L.val) * (k j : ℝ)) ^ 2)

@[simp] theorem momentumNorm_zero (L : SideLength) : momentumNorm L 0 = 0 := by
  simp [momentumNorm]

theorem momentumNorm_pos (L : SideLength) {k : Mode} (hk : k ≠ 0) :
    0 < momentumNorm L k := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  have hscale : 0 < 2 * Real.pi / L.val :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) L.property
  have hj' : (k j : ℝ) ≠ 0 := by exact_mod_cast hj
  apply Real.sqrt_pos.2
  exact (sq_pos_of_ne_zero (mul_ne_zero hscale.ne' hj')).trans_le
    (Finset.single_le_sum (f := fun i : Fin 3 ↦ (2 * Real.pi / L.val * (k i : ℝ)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))

namespace Occupation

variable {N : ℕ}

/-- The number of particles whose momentum length is at most the cutoff. -/
def ballCount (n : Occupation N) (L : SideLength) (s : ℝ) : ℕ :=
  n.counts.sum (fun k m ↦ if momentumNorm L k ≤ s then m else 0)

theorem ballCount_mono (n : Occupation N) (L : SideLength) :
    Monotone (n.ballCount L) := by
  intro s t hst
  classical
  unfold ballCount Finsupp.sum
  apply Finset.sum_le_sum
  intro k _
  by_cases hs : momentumNorm L k ≤ s
  · simp [hs, hs.trans hst]
  · simp [hs]

theorem ballCount_le (n : Occupation N) (L : SideLength) (s : ℝ) :
    n.ballCount L s ≤ N := by
  classical
  calc
    n.ballCount L s ≤ n.counts.sum (fun _ m ↦ m) := by
      unfold ballCount Finsupp.sum
      apply Finset.sum_le_sum
      intro k _
      change (if momentumNorm L k ≤ s then n.counts k else 0) ≤ n.counts k
      split_ifs <;> simp
    _ = N := n.total

@[simp] theorem ballCount_zero (n : Occupation N) (L : SideLength) :
    n.ballCount L 0 = n.counts 0 := by
  classical
  unfold ballCount Finsupp.sum
  rw [Finset.sum_eq_single (0 : Mode)]
  · simp
  · intro k _ hk
    simp [(momentumNorm_pos L hk).not_ge]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

/-- The random variable \(Y_L(s)\), with value zero in the empty sector. -/
def fraction (n : Occupation N) (L : SideLength) (s : ℝ) : ℝ :=
  (n.ballCount L s : ℝ) / N

theorem fraction_nonneg (n : Occupation N) (L : SideLength) (s : ℝ) :
    0 ≤ n.fraction L s := by
  unfold fraction
  positivity

theorem fraction_le_one (n : Occupation N) (L : SideLength) (s : ℝ) :
    n.fraction L s ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · simp [fraction, hN]
  · change (n.ballCount L s : ℝ) / N ≤ 1
    rw [div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N), one_mul]
    exact_mod_cast n.ballCount_le L s

theorem fraction_mono (n : Occupation N) (L : SideLength) :
    Monotone (n.fraction L) := by
  intro s t hst
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast n.ballCount_mono L hst

@[simp] theorem fraction_zero (n : Occupation N) (L : SideLength) :
    n.fraction L 0 = (n.counts 0 : ℝ) / N := by
  simp [fraction]

/-- The pathwise squared error at the two endpoints of the cutoff interval. -/
def cutoffError (n : Occupation N) (L : SideLength) (κ target : ℝ) : ℝ :=
  max ((n.fraction L 0 - target) ^ 2) ((n.fraction L κ - target) ^ 2)

private theorem sq_sub_le_max_of_between {a x b target : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    (x - target) ^ 2 ≤ max ((a - target) ^ 2) ((b - target) ^ 2) := by
  by_cases hx : x ≤ target
  · refine le_trans ?_ (le_max_left _ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 2 * target - x - a by linarith)]
  · refine le_trans ?_ (le_max_right _ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b + x - 2 * target by linarith)]

/-- The supremum in Theorem 1 attains its maximum at one of the two endpoints. -/
theorem cutoffError_eq_sSup (n : Occupation N) (L : SideLength) (κ target : ℝ)
    (hκ : 0 ≤ κ) :
    n.cutoffError L κ target = sSup ((fun s ↦ |n.fraction L s - target| ^ 2) ''
      Set.Icc (0 : ℝ) κ) := by
  have hzero : |n.fraction L 0 - target| ^ 2 ∈
      (fun s ↦ |n.fraction L s - target| ^ 2) '' Set.Icc (0 : ℝ) κ :=
    ⟨0, ⟨le_rfl, hκ⟩, rfl⟩
  have hκmem : |n.fraction L κ - target| ^ 2 ∈
      (fun s ↦ |n.fraction L s - target| ^ 2) '' Set.Icc (0 : ℝ) κ :=
    ⟨κ, ⟨hκ, le_rfl⟩, rfl⟩
  have hbound : ∀ x ∈ (fun s ↦ |n.fraction L s - target| ^ 2) '' Set.Icc (0 : ℝ) κ,
      x ≤ n.cutoffError L κ target := by
    rintro _ ⟨s, ⟨h0s, hsκ⟩, rfl⟩
    change |n.fraction L s - target| ^ 2 ≤ _
    rw [sq_abs]
    exact sq_sub_le_max_of_between (n.fraction_mono L h0s) (n.fraction_mono L hsκ)
  have hbdd : BddAbove ((fun s ↦ |n.fraction L s - target| ^ 2) '' Set.Icc (0 : ℝ) κ) :=
    ⟨_, hbound⟩
  apply le_antisymm
  · refine max_le ?_ ?_
    · simpa only [sq_abs] using le_csSup hbdd hzero
    · simpa only [sq_abs] using le_csSup hbdd hκmem
  · exact csSup_le ⟨_, hzero⟩ hbound

theorem cutoffError_mono (n : Occupation N) (L : SideLength) (target : ℝ)
    {κ κ' : ℝ} (hκ : 0 ≤ κ) (h : κ ≤ κ') :
    n.cutoffError L κ target ≤ n.cutoffError L κ' target := by
  apply max_le (le_max_left _ _)
  exact sq_sub_le_max_of_between (n.fraction_mono L hκ) (n.fraction_mono L h)

theorem cutoffError_nonneg (n : Occupation N) (L : SideLength) (κ target : ℝ) :
    0 ≤ n.cutoffError L κ target :=
  (sq_nonneg _).trans (le_max_left _ _)

theorem cutoffError_le_one (n : Occupation N) (L : SideLength) (κ : ℝ)
    {target : ℝ} (h0 : 0 ≤ target) (h1 : target ≤ 1) :
    n.cutoffError L κ target ≤ 1 := by
  have hs (s : ℝ) : (n.fraction L s - target) ^ 2 ≤ 1 := by
    have hl : -1 ≤ n.fraction L s - target := by linarith [n.fraction_nonneg L s]
    have hu : n.fraction L s - target ≤ 1 := by linarith [n.fraction_le_one L s]
    nlinarith [mul_nonneg (show 0 ≤ 1 - (n.fraction L s - target) by linarith)
      (show 0 ≤ 1 + (n.fraction L s - target) by linarith)]
  exact max_le (hs 0) (hs κ)

/-- The two-tail estimate in equation eq:bracket of Section 12. -/
theorem cutoffError_le_tails (n : Occupation N) (L : SideLength) {κ target : ℝ}
    (hκ : 0 ≤ κ) (ht0 : 0 ≤ target) (ht1 : target ≤ 1) :
    n.cutoffError L κ target ≤ max (target - n.fraction L 0) 0 +
      max (n.fraction L κ - target) 0 := by
  have hs (s : ℝ) (hs0 : 0 ≤ s) (hsκ : s ≤ κ) :
      (n.fraction L s - target) ^ 2 ≤ max (target - n.fraction L 0) 0 +
        max (n.fraction L κ - target) 0 := by
    have ha := n.fraction_mono L hs0
    have hb := n.fraction_mono L hsκ
    by_cases hst : n.fraction L s ≤ target
    · have hsq : (n.fraction L s - target) ^ 2 ≤ target - n.fraction L s := by
        have hupper : 0 ≤ 1 - (target - n.fraction L s) := by
          linarith [n.fraction_nonneg L s]
        nlinarith [mul_nonneg (sub_nonneg.mpr hst) hupper]
      linarith [le_max_left (target - n.fraction L 0) 0,
        le_max_right (n.fraction L κ - target) 0]
    · have hsq : (n.fraction L s - target) ^ 2 ≤ n.fraction L s - target := by
        have hupper : 0 ≤ 1 - (n.fraction L s - target) := by
          linarith [n.fraction_le_one L s]
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hst)) hupper]
      linarith [le_max_right (target - n.fraction L 0) 0,
        le_max_left (n.fraction L κ - target) 0]
  exact max_le (hs 0 le_rfl hκ) (hs κ hκ le_rfl)

end Occupation
end
end BoseEinstein
