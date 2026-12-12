import BoseEinstein.CanonicalCloseProbeMomentTail
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The paper's auxiliary child-grid and tilt scales -/

namespace BoseEinstein

open Filter Set GoodSiteRouting OAI.HardSphere
open scoped Topology ENNReal

noncomputable section

/-- Children per coordinate in a fixed-size parent cube. -/
def closeProbeSubdivision (u : ℝ) : ℕ :=
  ⌈u ^ (-(1 / 32) : ℝ)⌉₊

/-- Number of selected child cubes in each active parent. -/
def closeProbeSelectedCount (u : ℝ) : ℕ :=
  ⌊u ^ (3 / 200 : ℝ) * (closeProbeSubdivision u : ℝ) ^ 3⌋₊

/-- The tilt in the physical position-cut exponential moment. -/
def closeProbeTilt (u : ℝ) : ℝ := Real.log (1 / u) / 100

/-- The parent grid has side between one half and one once the physical
box side reaches one. -/
theorem closeProbe_parentMeshWidth (L : SideLength) (hL : 1 ≤ L.val) :
    let m := ⌈L.val⌉₊
    0 < m ∧ 1 / 2 ≤ torusMeshWidth L m ∧ torusMeshWidth L m ≤ 1 := by
  let m := ⌈L.val⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr L.property
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hUpper : (m : ℝ) ≤ 2 * L.val := by
    have h := Nat.ceil_lt_add_one L.property.le
    change (m : ℝ) < L.val + 1 at h
    linarith
  have hLower : L.val ≤ (m : ℝ) := Nat.le_ceil _
  exact ⟨hm, (le_div_iff₀ hm').mpr (by linarith), (div_le_iff₀ hm').mpr (by simpa using hLower)⟩

/-- The physical probe cover and packing can use fixed constants for
the nearly unit parent mesh, uniformly in the side and the fine mesh. -/
theorem closeProbe_parentMeshGeometry (L : SideLength) {k : ℕ} (hL : 1 ≤ L.val)
    (hR : 2 ≤ torusMeshWidth L k) :
    let m := ⌈L.val⌉₊
    200 * torusMeshWidth L k + 3 * torusMeshWidth L m < 202 * torusMeshWidth L k ∧
      2 * (200 * torusMeshWidth L k) + 3 * torusMeshWidth L m < 402 * torusMeshWidth L k := by
  obtain ⟨_, _, hW⟩ := closeProbe_parentMeshWidth L hL
  constructor <;> linarith only [hR, hW]

/-- For small positive dilute parameter the finer grid covers every
clearance pair, the moment charge grows in each captured pair, and the
weighted selected-volume fraction tends to zero. -/
theorem eventually_closeProbeParameters {W : ℝ} (hW : 0 < W) (B : ℝ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0,
      let n := closeProbeSubdivision u
      let k := closeProbeSelectedCount u
      let z := closeProbeTilt u
      0 < n ∧ 0 < k ∧ k ≤ n ^ 3 ∧ 0 ≤ z ∧
        u ^ (1 / 16 : ℝ) < W / (2 * n) ∧
        B ≤ (k : ℝ) / (n : ℝ) ^ 3 * Real.exp (2 * z) ∧
        (k : ℝ) / (n : ℝ) ^ 3 * Real.exp z ≤ u ^ (1 / 200 : ℝ) := by
  have hSmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u ^ (1 / 32 : ℝ) < W / 4 := by
    have h := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 32)).continuousAt (x := (0 : ℝ))
    have ht : Tendsto (fun u : ℝ ↦ u ^ (1 / 32 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ContinuousAt, Real.zero_rpow (by norm_num : (1 / 32 : ℝ) ≠ 0)] using
        (h.tendsto.mono_left nhdsWithin_le_nhds)
    exact ht.eventually (gt_mem_nhds (by positivity))
  have hNPower := (tendsto_atTop.1 (tendsto_rpow_neg_nhdsGT_zero
    (by norm_num : (-(63 / 800) : ℝ) < 0))) 2
  have hCharge := (tendsto_atTop.1 (tendsto_rpow_neg_nhdsGT_zero
    (by norm_num : (-(1 / 200) : ℝ) < 0))) (2 * B)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)), hSmall, hNPower, hCharge] with
    u hu hu₁ hSmall hNPower hCharge
  let n := closeProbeSubdivision u
  let k := closeProbeSelectedCount u
  let z := closeProbeTilt u
  have hu₀ : 0 < u := hu
  have hu₁' : u ≤ 1 := (show u < 1 from hu₁).le
  have h₁ : 1 ≤ u ^ (-(1 / 32) : ℝ) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hu₀ hu₁'
      (by norm_num : (-(1 / 32) : ℝ) ≤ 0)
  have hn₀ : 0 < n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hu₀ _)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hnGe : u ^ (-(1 / 32) : ℝ) ≤ (n : ℝ) := Nat.le_ceil _
  have hnLe : (n : ℝ) ≤ 2 * u ^ (-(1 / 32) : ℝ) := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hu₀.le (-(1 / 32) : ℝ))
    change (n : ℝ) < _ at h
    linarith
  let a := u ^ (3 / 200 : ℝ)
  let number := a * (n : ℝ) ^ 3
  have ha : 0 ≤ a := Real.rpow_nonneg hu₀.le _
  have ha₁ : a ≤ 1 := by
    simpa only [Real.one_rpow, a] using Real.rpow_le_rpow hu₀.le hu₁' (by norm_num : (0 : ℝ) ≤ 3 / 200)
  have hnPower : u ^ (-(63 / 800) : ℝ) ≤ number := calc
    _ = a * (u ^ (-(1 / 32) : ℝ)) ^ 3 := by
      dsimp only [a]
      rw [← Real.rpow_mul_natCast hu₀.le, ← Real.rpow_add hu₀]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hu₀.le _) hnGe _) ha
  have h2 : 2 ≤ number := hNPower.trans hnPower
  have hkLo : number / 2 ≤ (k : ℝ) := by
    have h : number < (k : ℝ) + 1 := Nat.lt_floor_add_one number
    linarith
  have hkHi : (k : ℝ) ≤ number := Nat.floor_le (by positivity)
  have hk₀ : 0 < k := Nat.cast_pos.mp (by linarith : 0 < (k : ℝ))
  have hk : k ≤ n ^ 3 := by
    exact_mod_cast hkHi.trans (mul_le_of_le_one_left (by positivity) ha₁)
  have hFracLo : a / 2 ≤ (k : ℝ) / (n : ℝ) ^ 3 := by
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 3)).mpr
    dsimp only [number] at hkLo
    linarith
  have hFracHi : (k : ℝ) / (n : ℝ) ^ 3 ≤ a :=
    (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 3)).mpr hkHi
  have hz₀ : 0 ≤ z := by
    unfold z closeProbeTilt
    exact div_nonneg (Real.log_nonneg ((one_le_div₀ hu₀).mpr hu₁')) (by norm_num)
  have he : Real.exp z = u ^ (-(1 / 100) : ℝ) := by
    rw [Real.rpow_def_of_pos hu₀]
    unfold z closeProbeTilt
    rw [one_div, Real.log_inv]
    congr 1
    ring
  have he2 : Real.exp (2 * z) = u ^ (-(1 / 50) : ℝ) := by
    have hEq : 2 * z = z + z := by ring
    rw [hEq, Real.exp_add, he, ← Real.rpow_add hu₀]
    norm_num
  refine ⟨hn₀, hk₀, hk, hz₀, ?_, ?_, ?_⟩
  · apply (lt_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mpr
    have hMul : u ^ (1 / 16 : ℝ) * (2 * (n : ℝ)) ≤ 4 * u ^ (1 / 32 : ℝ) := calc
      _ ≤ u ^ (1 / 16 : ℝ) * (2 * (2 * u ^ (-(1 / 32) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnLe (by norm_num)) (Real.rpow_nonneg hu₀.le _)
      _ = _ := by
        rw [show u ^ (1 / 16 : ℝ) * (2 * (2 * u ^ (-(1 / 32) : ℝ))) =
          4 * (u ^ (1 / 16 : ℝ) * u ^ (-(1 / 32) : ℝ)) by ring, ← Real.rpow_add hu₀]
        norm_num
    exact hMul.trans_lt (by linarith)
  · calc
      _ ≤ u ^ (-(1 / 200) : ℝ) / 2 := by linarith
      _ = (a / 2) * Real.exp (2 * z) := by
        rw [he2, div_mul_eq_mul_div]; dsimp only [a]
        rw [← Real.rpow_add hu₀]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hFracLo (Real.exp_nonneg _)
  · refine (mul_le_mul_of_nonneg_right hFracHi (Real.exp_nonneg _)).trans_eq ?_
    rw [he, show a = u ^ (3 / 200 : ℝ) from rfl, ← Real.rpow_add hu₀]
    norm_num

/-- A concrete cyclic offset group for the selected physical children. -/
theorem exists_closeProbeCyclicShape {n k : ℕ} (hn : 0 < n) (hk : k ≤ n ^ 3) :
    letI : NeZero (n ^ 3) := ⟨(pow_pos hn 3).ne'⟩
    ∃ (_ : Child n ≃ ZMod (n ^ 3)) (shape : Finset (ZMod (n ^ 3))), shape.card = k := by
  let _ : NeZero (n ^ 3) := ⟨(pow_pos hn 3).ne'⟩
  have hCard : Fintype.card (ZMod (n ^ 3)) = n ^ 3 := ZMod.card _
  refine ⟨Fintype.equivOfCardEq (by simp [hCard]), ?_⟩
  obtain ⟨shape, _, h⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (ZMod (n ^ 3)))) (by simpa [hCard] using hk)
  exact ⟨shape, h⟩

/-- With any fixed finite per-site moment cost, the manuscript's scales
make the retained close-probe gain exceed the cost after packing. -/
theorem eventually_closeProbeParameters_dominate_packing {W : ℝ} (hW : 0 < W)
    (D : ℕ) (hD : 0 < D) {M p : ℝ≥0∞} (hM : M ≠ ∞) (hp₀ : 0 < p) :
    ∀ᶠ u : ℝ in 𝓝[>] 0,
      let n := closeProbeSubdivision u
      let k := closeProbeSelectedCount u
      let z := closeProbeTilt u
      let base := ENNReal.ofReal ((k : ℝ) / (n : ℝ) ^ 3 * Real.exp (2 * z))
      0 < n ∧ 0 < k ∧ k ≤ n ^ 3 ∧ 0 ≤ z ∧ u ^ (1 / 16 : ℝ) < W / (2 * n) ∧
        1 ≤ base ∧ 8 * M ≤ p * base ^ (1 / (D : ℝ)) ∧
        (k : ℝ) / (n : ℝ) ^ 3 * (Real.exp z - 1) ≤ u ^ (1 / 200 : ℝ) := by
  let A := max 1 (8 * M / p)
  have hA : A ≠ ∞ := ne_of_lt (max_lt (by simp) (ENNReal.div_lt_top (ENNReal.mul_ne_top (by simp) hM) hp₀.ne'))
  have hA₁ : 1 ≤ A := le_max_left _ _
  let B := (A ^ D).toReal
  have hB : ENNReal.ofReal B = A ^ D := ENNReal.ofReal_toReal (ENNReal.pow_ne_top hA)
  filter_upwards [eventually_closeProbeParameters hW B] with u hu
  obtain ⟨hn, hk₀, hk, hz, hClear, hGain, hLoss⟩ := hu
  refine ⟨hn, hk₀, hk, hz, hClear, ?_, ?_, ?_⟩
  · exact (one_le_pow₀ hA₁).trans (hB ▸ ENNReal.ofReal_le_ofReal hGain)
  · let b := ENNReal.ofReal ((closeProbeSelectedCount u : ℝ) / (closeProbeSubdivision u : ℝ) ^ 3 *
      Real.exp (2 * closeProbeTilt u))
    have hb : A ^ D ≤ b := hB ▸ ENNReal.ofReal_le_ofReal hGain
    have hRoot : A ≤ b ^ (1 / (D : ℝ)) := by
      have h := ENNReal.rpow_le_rpow hb (by positivity : 0 ≤ 1 / (D : ℝ))
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hD.ne'),
        ENNReal.rpow_one] at h
      exact h
    have hDiv : 8 * M / p ≤ b ^ (1 / (D : ℝ)) := (le_max_right _ _).trans hRoot
    have hPos : 0 < b ^ (1 / (D : ℝ)) := zero_lt_one.trans_le (hA₁.trans hRoot)
    exact (ENNReal.div_le_iff_le_mul (Or.inl hp₀.ne') (Or.inr hPos.ne')).mp hDiv |>.trans_eq (mul_comm _ _)
  · exact (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)).trans hLoss

/-- The child clearance follows from the side bound uniformly over all
the large boxes with the concrete nearly unit parent meshes. -/
theorem eventually_closeProbeClearance_uniform_parentMesh :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ L : SideLength, 1 ≤ L.val →
      let m := ⌈L.val⌉₊
      let n := closeProbeSubdivision u
      u ^ (1 / 16 : ℝ) < torusMeshWidth L (m * n) / 2 := by
  filter_upwards [eventually_closeProbeParameters (W := 1 / 2) (by norm_num) 0] with u hu L hL
  obtain ⟨_, hW, _⟩ := closeProbe_parentMeshWidth L hL
  obtain ⟨_, _, _, _, hClear, _, _⟩ := hu
  let m := ⌈L.val⌉₊
  let n := closeProbeSubdivision u
  have hWidth : torusMeshWidth L (m * n) = torusMeshWidth L m / (n : ℝ) := by
    rw [torusMeshWidth, torusMeshWidth, Nat.cast_mul, div_div]
  change u ^ (1 / 16 : ℝ) < torusMeshWidth L (m * n) / 2
  rw [hWidth, div_div, mul_comm (n : ℝ) 2]
  exact hClear.trans_le (div_le_div_of_nonneg_right hW (by positivity))

end
end BoseEinstein
