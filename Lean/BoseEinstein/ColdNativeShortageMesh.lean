import BoseEinstein.ColdNativeShortageTail
import BoseEinstein.ColdGraphPhysicalProbe
import BoseEinstein.CanonicalSubperiodTrimmedPathHits

/-! # Physical mesh bounds for the cold shortage diameter profile -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting OAI.HardSphere
open scoped ENNReal Classical Topology

open private sqrt_coldCoverGaussianProfile from BoseEinstein.ColdGraphPhysicalProbe

noncomputable section

/-- For any nonempty collection of fine sites, the distance to the balls
of twice the fine width is an admissible distance for the short-arc bound.
Its heat and volume factors are uniform in the torus and the site choice. -/
theorem exists_coldShortageMeshProfile_bounds {c : ℝ} (hc : 0 < c) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (L : SideLength) {m : ℕ}, 0 < m →
      ∀ (S : Finset (Child m)) [Nonempty S] {r : ℝ}, 0 < r → r ≤ (torusMeshWidth L m) ^ 2 / 2 →
      let radius := torusMeshWidth L m
      let center := fun i : S ↦ torusMeshCenter L i.val
      let U := ⋃ j ∈ S, torusTrimmedMeshCell L j (1 / 4)
      let d := coldCoverDistance L (2 * radius) center
      let ψ := coldCoverGaussianProfile L center (2 * radius) (c / 4) r
      let D := Real.exp (2 + 1 / (4 * ((c / 8) / 1)))
      let A := D * ((S.card : ℝ) * (6 * radius) ^ 3)
      let M := H / (Real.sqrt (r + r)) ^ 3
      Measurable d ∧ (∀ x, 0 ≤ d x) ∧
      (∀ x y, y ∈ U → d x ≤ torusDistance L x y) ∧
      0 ≤ M ∧ 0 ≤ A ∧
      (∀ x y, freeTorusHeatKernel L (r + r) x y ≤ ENNReal.ofReal M) ∧
      ((∫⁻ x, ENNReal.ofReal (Real.sqrt (ψ x))) ≤ ENNReal.ofReal A) ∧
      (∀ x, Real.sqrt (ψ x) ≤ D * sparseTorusEnvelopeReal L radius center x) := by
  obtain ⟨H, hH, hHeat⟩ := exists_freeTorusHeatKernel_coldGraph_bound
  refine ⟨H, hH, ?_⟩
  intro L m hm S hNonempty r hr hrWidth radius center U d ψ D A M
  have hRadius : 0 < radius := div_pos L.property (Nat.cast_pos.mpr hm)
  have hRadiusSide : radius ≤ L.val := div_le_self L.property.le (by exact_mod_cast hm)
  have hrSide : r + r ≤ L.val ^ 2 := by
    linarith only [hrWidth, pow_le_pow_left₀ hRadius.le hRadiusSide 2]
  have hrScale : r ≤ 1 * radius ^ 2 := by linarith only [hrWidth, sq_nonneg radius]
  have hExp : 0 ≤ D := Real.exp_nonneg _
  have hA : 0 ≤ A := mul_nonneg hExp (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  have hDist (x y : Torus L) (hy : y ∈ U) : d x ≤ torusDistance L x y := by
    obtain ⟨j, hj, hy⟩ : ∃ j ∈ S, y ∈ torusTrimmedMeshCell L j (1 / 4) := by
      simpa only [U, mem_iUnion, exists_prop] using hy
    apply coldCoverDistance_le_torusDistance
    exact ⟨⟨j, hj⟩, (torusDistance_meshCenter_le_of_mem_trimmed L hm j (by norm_num) hy).trans_lt
      (by linarith only [hRadius])⟩
  have hSqrt (x : Torus L) : Real.sqrt (ψ x) = Real.exp (-(c / 8) * d x ^ 2 / r) := by
    rw [sqrt_coldCoverGaussianProfile]
    unfold coldCoverGaussianProfile
    congr 2
    ring
  have hMass : (∫⁻ x, ENNReal.ofReal (Real.sqrt (ψ x))) ≤ ENNReal.ofReal A := by
    simp_rw [hSqrt]
    simpa only [d, A, D, Fintype.card_coe, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _ : (0 : ℝ) ≤ _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)] using
      lintegral_coldCoverGaussian_le L center (by positivity : 0 < c / 8)
        (by norm_num : (0 : ℝ) < 1) hr hRadius hrScale 2
  refine ⟨(continuous_coldCoverDistance L _ center).measurable, coldCoverDistance_nonneg L _ center,
    hDist, div_nonneg hH (by positivity), hA, hHeat L (add_pos hr hr) hrSide, hMass, ?_⟩
  intro x
  have hEnv₀ : 0 ≤ sparseTorusEnvelopeReal L radius center x :=
    Finset.sum_nonneg (fun _ _ ↦ Real.exp_nonneg _)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hExp hEnv₀)).mp
  rw [hSqrt, ENNReal.ofReal_mul hExp, ← sparseTorusEnvelope_eq_ofReal]
  exact coldCoverGaussian_le_sparseTorusEnvelope L center (by positivity : 0 < c / 8)
    (by norm_num : (0 : ℝ) < 1) hr hRadius hrScale 2 x

/-- At time `t * R²` the Gaussian charge is smaller than the squared
time fraction, uniformly in the cell width. -/
theorem eventually_coldShortageMesh_charge_le {c : ℝ} (hc : 0 < c) {G : ℝ≥0∞} (hG : G < ∞) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {R μ : ℝ}, 0 < R → t * R ^ 2 * μ ≤ 1 →
      ENNReal.ofReal (Real.exp ((t * R ^ 2) * μ)) *
        (ENNReal.ofReal (Real.exp 4 - 1) * G * ENNReal.ofReal (Real.exp (-c * (R / 8) ^ 2 / (t * R ^ 2)))) ≤
          (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (t ^ 2) := by
  let K := Real.exp 1 * (Real.exp 4 - 1) * G.toReal
  have hK₀ : 0 ≤ K := mul_nonneg (mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.one_le_exp (by norm_num))))
    ENNReal.toReal_nonneg
  have hLimit : Tendsto (fun t : ℝ ↦ K * (t⁻¹ ^ 2 * Real.exp (-(c / 64) * t⁻¹))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 : ℕ) : ℝ) (c / 64) (by positivity)).comp
        tendsto_inv_nhdsGT_zero).const_mul K
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    hLimit.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with t ht hSmall
  have ht₀ : 0 < t := ht
  intro R μ hR hSlope
  have hGaussian : -c * (R / 8) ^ 2 / (t * R ^ 2) = -(c / 64) * t⁻¹ := by
    field_simp [hR.ne', ht₀.ne']
    ring
  have hBound : K * Real.exp (-(c / 64) * t⁻¹) ≤ t ^ 2 / 2 := by
    apply (mul_le_mul_iff_right₀ (pow_pos (inv_pos.mpr ht₀) 2)).mp
    rw [show t⁻¹ ^ 2 * (t ^ 2 / 2) = 1 / 2 by field_simp [ht₀.ne']]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hSmall.le
  have hTilt : 0 ≤ Real.exp 4 - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  calc
    _ ≤ ENNReal.ofReal (Real.exp 1) *
        (ENNReal.ofReal (Real.exp 4 - 1) * G * ENNReal.ofReal (Real.exp (-(c / 64) * t⁻¹))) := by
      rw [hGaussian]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hSlope)) le_rfl
    _ = ENNReal.ofReal (K * Real.exp (-(c / 64) * t⁻¹)) := by
      rw [ENNReal.ofReal_mul hK₀]
      dsimp only [K]
      rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) hTilt),
        ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal hG.ne]
      ac_rfl
    _ ≤ ENNReal.ofReal (t ^ 2 / 2) := ENNReal.ofReal_le_ofReal hBound
    _ = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (t ^ 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]

/-- The ring and string error in the shifted moment is an arbitrarily
small multiple of the coarse count scale for one short time fraction. -/
theorem eventually_coldShortageMesh_graphCost_le {H A₀ budget : ℝ}
    (hH : 0 ≤ H) (hA₀ : 0 ≤ A₀) (hBudget : 0 < budget) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t ^ 2 ≤ 1 / 2 ∧ ∀ {R W : ℝ}, 1 ≤ R → 0 ≤ W →
      let θ := t ^ 2
      let r := t * R ^ 2
      let M := H / (Real.sqrt (r + r)) ^ 3
      let A := A₀ * W
      θ * M * A + 2 * (θ * M) * (θ * A) ≤ budget * W := by
  have hScale : Tendsto (fun t : ℝ ↦ (2 * H * A₀) * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).const_mul (2 * H * A₀)
  have hTime : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    hTime.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    hScale.eventually_lt_const hBudget] with t ht htSmall hRate
  have ht₀ : 0 < t := ht
  have hθ : t ^ 2 ≤ 1 / 2 := by
    calc
      t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ ht₀.le htSmall.le 2
      _ ≤ _ := by norm_num
  refine ⟨hθ, ?_⟩
  intro R W hR hW θ r M A
  have hM : 0 ≤ M := div_nonneg hH (by positivity)
  have hA : 0 ≤ A := mul_nonneg hA₀ hW
  have hProd : 0 ≤ θ * M * A := mul_nonneg (mul_nonneg (sq_nonneg _) hM) hA
  have hTimeLe : t ≤ r := le_mul_of_one_le_right ht₀.le (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hR 2)
  have hsqrt := Real.sqrt_pos.2 ht₀
  have hHeat : M ≤ H / (Real.sqrt t) ^ 3 := by
    apply div_le_div_of_nonneg_left hH (pow_pos hsqrt 3)
    exact pow_le_pow_left₀ hsqrt.le (Real.sqrt_le_sqrt (hTimeLe.trans (le_add_of_nonneg_right (by positivity)))) 3
  calc
    _ = (1 + 2 * θ) * (θ * M * A) := by ring
    _ ≤ 2 * (θ * M * A) := mul_le_mul_of_nonneg_right (by dsimp only [θ]; linarith only [hθ]) hProd
    _ ≤ 2 * (θ * (H / (Real.sqrt t) ^ 3) * A) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHeat (sq_nonneg _)) hA) (by norm_num)
    _ = ((2 * H * A₀) * Real.sqrt t) * W := by
      dsimp only [θ, A]
      rw [show t ^ 2 = ((Real.sqrt t) ^ 2) ^ 2 by rw [Real.sq_sqrt ht₀.le]]
      field_simp [hsqrt.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hRate.le hW

end
end BoseEinstein
