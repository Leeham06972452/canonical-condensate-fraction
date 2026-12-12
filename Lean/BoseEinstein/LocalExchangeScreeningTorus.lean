import BoseEinstein.LocalExchangeScreening
import BoseEinstein.LocalTorusPositionChart
import BoseEinstein.VacancyRadialCutoff

/-!
# Periodic pair tests for local exchange

A test is a short-range periodic bump in the difference of the two
positions, times the spatial screen on the auxiliary coordinate. The
same difference kernel can be used for a mixed pair in a common chart
and for two auxiliary particles on their own torus.
-/

namespace BoseEinstein

open Set

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Proximity of target `x` to auxiliary particle `y`, localized by `zone`.
The arguments are periodic positions, including in auxiliary-only tests. -/
def exchangeTorusPairTest (L : SideLength) (r : ℝ) (zone : Torus L → ℝ)
    (x y : Torus L) : ℝ :=
  zone y * (1 - torusVacancyCutoff L r 0 (y - x))

private theorem exchangeTorusPair_distance (L : SideLength) (x y : Torus L) :
    torusDistance L (y - x) 0 = torusDistance L y x := by
  unfold torusDistance
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change dist (y j - x j) 0 ^ 2 = dist (y j) (x j) ^ 2
  rw [dist_zero_right, dist_eq_norm]

theorem exchangeTorusPairTest_mem_Icc (L : SideLength) (r : ℝ) (zone : Torus L → ℝ)
    (x y : Torus L) (hz : zone y ∈ Icc (0 : ℝ) 1) :
    exchangeTorusPairTest L r zone x y ∈ Icc (0 : ℝ) 1 := by
  have h := torusVacancyCutoff_mem_Icc L r 0 (y - x)
  exact ⟨mul_nonneg hz.1 (sub_nonneg.mpr h.2),
    (mul_le_of_le_one_left (sub_nonneg.mpr h.2) hz.2).trans (sub_le_self _ h.1)⟩

theorem exchangeTorusPairTest_eq_one (L : SideLength) {r : ℝ} (hr : 0 < r)
    (zone : Torus L → ℝ) {x y : Torus L} (hz : zone y = 1)
    (hxy : torusDistance L y x ≤ 2 * r) : exchangeTorusPairTest L r zone x y = 1 := by
  have h : torusDistance L (y - x) 0 ≤ 9 * r / 4 := by
    rw [exchangeTorusPair_distance]
    linarith
  simp [exchangeTorusPairTest, hz, torusVacancyCutoff_eq_zero L hr h]

theorem exchangeTorusPairTest_eq_zero (L : SideLength) {r : ℝ} (hr : 0 < r)
    (zone : Torus L → ℝ) {x y : Torus L} (hxy : 3 * r ≤ torusDistance L y x) :
    exchangeTorusPairTest L r zone x y = 0 := by
  rw [← exchangeTorusPair_distance] at hxy
  simp [exchangeTorusPairTest, torusVacancyCutoff_eq_one L hr hxy]

/-- The pair screen is smooth in the two lifted positions whenever the
auxiliary spatial cutoff is smooth in periodic coordinates. -/
theorem contDiff_exchangeTorusPairTest (L : SideLength) {r : ℝ} (hr : 0 < r)
    (hL : 6 * r < L.val) (zone : Torus L → ℝ)
    (hz : ContDiff ℝ smoothOrder (zone ∘ localTorusPositionProject L)) :
    ContDiff ℝ smoothOrder (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      exchangeTorusPairTest L r zone (localTorusPositionProject L p.1)
        (localTorusPositionProject L p.2)) := by
  have hVac : ContDiff ℝ smoothOrder (fun p : Fin 3 → ℝ ↦
      torusVacancyCutoff L r 0 (localTorusPositionProject L p)) := by
    have h := Complex.reCLM.contDiff.comp (contDiff_torusVacancyCutoff_lift L hr hL 0)
    change ContDiff ℝ smoothOrder (fun p : Fin 3 → ℝ ↦
      (torusVacancyCutoff L r 0 (localTorusPositionProject L p) : ℂ).re) at h
    simpa only [Complex.ofReal_re] using h
  simp_rw [exchangeTorusPairTest, ← localTorusPositionProject_sub]
  exact (hz.comp contDiff_snd).mul (contDiff_const.sub (hVac.comp (contDiff_snd.sub contDiff_fst)))

/-- At a fully screened site a close cross-source pair forces the
retained amplitude of the auxiliary particle to vanish. -/
theorem exchangeTorusPair_cos_eq_zero {ι : Type*} (s : Finset ι) (L : SideLength)
    {r : ℝ} (hr : 0 < r) (zone : Torus L → ℝ) (targets : ι → Torus L) (y : Torus L)
    {i : ι} (hi : i ∈ s) (hz : zone y = 1) (hxy : torusDistance L y (targets i) ≤ 2 * r) :
    Real.cos (exchangeScreenAngle s (fun b ↦ exchangeTorusPairTest L r zone (targets b) y)) = 0 :=
  exchangeScreenAngle_cos_eq_zero hi (exchangeTorusPairTest_eq_one L hr zone hz hxy)

/-- A Cartesian displacement interpreted on the torus. -/
def exchangeTorusShift (L : SideLength) (j : Fin 3) (t : ℝ) : Torus L :=
  localTorusPositionProject L (t • (Pi.single j 1 : Fin 3 → ℝ))

@[simp] theorem exchangeTorusShift_zero (L : SideLength) (j : Fin 3) :
    exchangeTorusShift L j 0 = 0 := by
  funext k
  simp [exchangeTorusShift, localTorusPositionProject]

private theorem exchangeTorusShift_sub (L : SideLength) (j : Fin 3) (t s : ℝ) :
    exchangeTorusShift L j t - exchangeTorusShift L j s = exchangeTorusShift L j (t - s) := by
  rw [exchangeTorusShift, exchangeTorusShift, exchangeTorusShift, ← localTorusPositionProject_sub, sub_smul]

/-- Differentiate the pair test along one coordinate of either particle.
The two endpoint derivatives of the distance cutoff use opposite signs.
The zone derivative contributes only for an auxiliary displacement. -/
theorem hasDerivAt_exchangeTorusPairTest (L : SideLength) {r : ℝ} (hr : 0 < r)
    (hL : 6 * r < L.val) (zone : Torus L → ℝ) (x y : Torus L) (j : Fin 3)
    (dx dy dw : ℝ) (hz : HasDerivAt (fun t ↦ zone (y + exchangeTorusShift L j (dy * t))) dw 0) :
    HasDerivAt (fun t ↦ exchangeTorusPairTest L r zone (x + exchangeTorusShift L j (dx * t))
      (y + exchangeTorusShift L j (dy * t)))
      (dw * (1 - torusVacancyCutoff L r 0 (y - x)) -
        zone y * (torusVacancyPartial L r 0 j (y - x) * (dy - dx))) 0 := by
  let f (t : ℝ) := torusVacancyCutoff L r 0 (y - x + exchangeTorusShift L j t)
  have hf : HasDerivAt f (torusVacancyPartial L r 0 j (y - x)) ((dy - dx) * 0) := by
    rw [mul_zero]
    change HasDerivAt (fun t : ℝ ↦ torusVacancyCutoff L r 0
      (y - x + fun k ↦ (((t • (Pi.single j 1 : Fin 3 → ℝ)) k : ℝ) : AddCircle L.val))) _ 0
    exact hasDerivAt_torusVacancyCutoff L hr hL 0 (y - x) j
  have hArg : HasDerivAt (fun t : ℝ ↦ (dy - dx) * t) (dy - dx) 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (dy - dx)
  have hVac := hf.comp 0 hArg
  have hInner (t : ℝ) : (y + exchangeTorusShift L j (dy * t)) -
      (x + exchangeTorusShift L j (dx * t)) = y - x + exchangeTorusShift L j ((dy - dx) * t) := by
    rw [add_sub_add_comm, exchangeTorusShift_sub, sub_mul]
  have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hVac).mul hz
  simp [f] at h
  convert h using 1
  · funext t
    simp [exchangeTorusPairTest, hInner, mul_comm]
  · ring

/-- The actual two-particle Cartesian gradient bound. It vanishes away
from close pairs and is uniform in the size of the torus. The input `dw`
contains the three coordinate derivatives of the auxiliary zone cutoff. -/
theorem exists_exchangeTorusPairTest_gradient_bound :
    ∃ C > (0 : ℝ), ∀ (L : SideLength) {r : ℝ}, 0 < r → 6 * r < L.val →
      ∀ (zone : Torus L → ℝ) (x y : Torus L) (B : ℝ) (dw : Fin 3 → ℝ),
        0 ≤ B → zone y ∈ Icc (0 : ℝ) 1 → (∀ j, |dw j| ≤ B / r) →
        (∑ j : Fin 3, ((zone y * torusVacancyPartial L r 0 j (y - x)) ^ 2 +
          (dw j * (1 - torusVacancyCutoff L r 0 (y - x)) -
            zone y * torusVacancyPartial L r 0 j (y - x)) ^ 2)) ≤
        if torusDistance L y x ≤ 3 * r then 6 * ((B + C) / r) ^ 2 else 0 := by
  obtain ⟨C, hC, hBound⟩ := exists_torusVacancyPartial_le
  refine ⟨C, hC, fun L r hr hL zone x y B dw hB hz hD ↦ ?_⟩
  by_cases hxy : torusDistance L y x ≤ 3 * r
  · rw [ite_eq_left hxy]
    have hVac := torusVacancyCutoff_mem_Icc L r 0 (y - x)
    calc
      _ ≤ ∑ _ : Fin 3, (((B + C) / r) ^ 2 + ((B + C) / r) ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        have hZone : |zone y * torusVacancyPartial L r 0 j (y - x)| ≤ C / r := by
          rw [abs_mul, abs_of_nonneg hz.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans (hBound L hr hL 0 (y - x) j)
        have hDW : |dw j * (1 - torusVacancyCutoff L r 0 (y - x))| ≤ B / r := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hVac.2)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hVac.1)).trans (hD j)
        let v := dw j * (1 - torusVacancyCutoff L r 0 (y - x))
        let w := zone y * torusVacancyPartial L r 0 j (y - x)
        have hAux : |v - w| ≤ (B + C) / r := by
          calc
            _ ≤ |v - 0| + |0 - w| := abs_sub_le _ _ _
            _ = |v| + |w| := by simp
            _ ≤ _ := by
              rw [add_div]
              exact add_le_add hDW hZone
        have hPhys := hZone.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hB) hr.le)
        simpa only [sq_abs] using add_le_add (pow_le_pow_left₀ (abs_nonneg _) hPhys 2)
          (pow_le_pow_left₀ (abs_nonneg _) hAux 2)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  · have hfar : 3 * r < torusDistance L (y - x) 0 := by
      rw [exchangeTorusPair_distance]
      exact lt_of_not_ge hxy
    simp [hxy, torusVacancyCutoff_eq_one L hr hfar.le, fun j ↦ torusVacancyPartial_eq_zero L hr hL j hfar]

end
end BoseEinstein
