import BoseEinstein.ColdNativeUpperSitePressure
import BoseEinstein.SparseThinPressureMesh

/-! # Geometry and overlap for the physical sparse pressure estimate -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteWitness OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- One admissible coarse mesh has uniformly bounded integer overlap. -/
theorem exists_coldSparsePressureOverlap (L : SideLength) (m : ℕ) {r K ζ : ℝ}
    (hr : 0 < r) (hrK : r ≤ K) (hζ : 0 ≤ ζ)
    (hLo : K ≤ torusMeshWidth L m) (hHi : torusMeshWidth L m ≤ 2 * K) :
    ∃ overlap : ℕ,
      108 * ENNReal.ofReal ((torusMeshWidth L m / r) ^ ζ) ≤ (overlap : ℝ≥0∞) ∧
      (overlap : ℝ) ≤ (108 * (2 : ℝ) ^ ζ + 1) * (K / r) ^ ζ := by
  have hK : 0 < K := hr.trans_le hrK
  let d := torusMeshWidth L m
  let a := 108 * (d / r) ^ ζ
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg (hK.le.trans hLo) hr.le) _)
  let o := ⌈a⌉₊
  refine ⟨o, ?_, ?_⟩
  · have h := ENNReal.ofReal_le_ofReal (Nat.le_ceil a)
    rwa [ENNReal.ofReal_mul (by norm_num : 0 ≤ (108 : ℝ)), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast] at h
  · have hPow : (d / r) ^ ζ ≤ (2 : ℝ) ^ ζ * (K / r) ^ ζ := by
      rw [← Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (div_nonneg hK.le hr.le), ← mul_div_assoc]
      exact Real.rpow_le_rpow (div_nonneg (hK.le.trans hLo) hr.le)
        (div_le_div_of_nonneg_right hHi hr.le) hζ
    have hPow₁ : 1 ≤ (K / r) ^ ζ := Real.one_le_rpow ((le_div_iff₀ hr).2 (by simpa using hrK)) hζ
    have h := (Nat.ceil_lt_add_one ha).le
    change (o : ℝ) ≤ a + 1 at h
    calc
      _ ≤ a + 1 := h
      _ ≤ 108 * ((2 : ℝ) ^ ζ * (K / r) ^ ζ) + (K / r) ^ ζ :=
        add_le_add (mul_le_mul_of_nonneg_left hPow (by norm_num)) hPow₁
      _ = _ := by ring

/-- Rounding the healing grid and the integer overlap preserves uniform
constants on the true periodic box. -/
theorem exists_coldSparsePressureGrid (L : SideLength) {r K ζ : ℝ}
    (hr : 0 < r) (hrK : r ≤ K) (hSide : 4 * K < L.val) (hζ : 0 ≤ ζ) :
    ∃ m : ℕ, 0 < m ∧ K ≤ torusMeshWidth L m ∧ torusMeshWidth L m ≤ 2 * K ∧
      ∃ overlap : ℕ,
        108 * ENNReal.ofReal ((torusMeshWidth L m / r) ^ ζ) ≤ (overlap : ℝ≥0∞) ∧
        (overlap : ℝ) ≤ (108 * (2 : ℝ) ^ ζ + 1) * (K / r) ^ ζ := by
  have hK : 0 < K := hr.trans_le hrK
  obtain ⟨m, hm, hLo, hHi⟩ := exists_torusMeshWidth_between L (a := 8 * K)
    (by positivity) (by linarith only [hSide, hK])
  have hd : K ≤ torusMeshWidth L m := by linarith only [hLo]
  have hd' : torusMeshWidth L m ≤ 2 * K := by linarith only [hHi]
  exact ⟨m, hm, hd, hd', exists_coldSparsePressureOverlap L m hr hrK hζ hd hd'⟩

/-- Enlarging the fine-site envelope by the smoothing factor preserves
its growth bound with one absolute enlarged constant. -/
theorem sparseTorusGrowth_subperiodWitnessSites_wide (L : SideLength) {m n N : ℕ}
    (hm : 0 < m) (hMesh : m = n * N) {K ζ : ℝ} (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1)
    (V : Finset GoodSiteWitness.Position)
    (hV : BalancedPeriodicSites n N (4 * K / torusMeshWidth L m) ζ V)
    (hValid : ∀ w ∈ V, ∀ j, w j < m) :
    SparseTorusGrowth L (fun i : subperiodWitnessSites V hValid ↦ torusMeshCenter L i.val)
      ((Real.pi / 2) * torusMeshWidth L m) K 108 ζ := by
  let R := torusMeshWidth L m
  have hR : 0 < R := div_pos L.property (Nat.cast_pos.mpr hm)
  have hπ : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hπ' : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  have hRwide : R ≤ (Real.pi / 2) * R := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ hR.le
  have h := (sparseTorusGrowth_subperiodWitnessSites L hm hMesh V hV hValid).expandFineScale hR hRwide
  rw [mul_div_cancel_right₀ _ hR.ne'] at h
  have hPow : (Real.pi / 2) ^ ζ ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ ζ := Real.rpow_le_rpow (by positivity) hπ' hζ₀
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hζ₁
      _ = _ := Real.rpow_one _
  have hConst : 54 * ENNReal.ofReal ((Real.pi / 2) ^ ζ) ≤ (108 : ℝ≥0∞) := calc
    _ ≤ 54 * ENNReal.ofReal (2 : ℝ) := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hPow)
    _ = _ := by norm_num
  intro x s hs hlo
  exact (h x s hs hlo).trans (mul_le_mul' hConst le_rfl)

end
end BoseEinstein
