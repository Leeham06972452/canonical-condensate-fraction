import BoseEinstein.PinnedBridgeLegContact
import BoseEinstein.ConfinementGeometry

/-!
# Uniform disappearance of self-contact as the interaction range shrinks

A polynomial choice of mesh size makes the Gaussian small-ball term
and the fluctuation term both vanish. In a large torus the lifted
positions cannot wrap while their fluctuations stay below a quarter
of the side length.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Bridge OAI.HardSphere.PathCutoff OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 650000 in
/-- Uniform small-range control of self-contact for two distinct fixed legs. -/
theorem smallRange_pinnedBridgeLegContact {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ t₁)
    {k : ℕ} (i j : Fin k) (hij : i < j) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > (0 : ℝ), ∀ r ∈ Icc 0 r₀, ∀ t ∈ Icc t₀ t₁,
      OAI.HardSphere.Bridge.law (pinnedBridgeBinContact t r i j) ≤ ENNReal.ofReal ε := by
  let d := ((j : ℝ) - (i : ℝ)) / (k : ℝ)
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr i.pos
  have hd : 0 < d := div_pos (sub_pos.mpr (by exact_mod_cast hij)) hk
  have hd₁ : d < 1 := by
    apply (div_lt_one hk).mpr
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have hj : (j : ℝ) < k := Nat.cast_lt.mpr j.isLt
    linarith
  let v (t : ℝ) := (scaledBridgeDifferenceVariance t d : ℝ)
  let D (t : ℝ) := (Real.sqrt (2 * Real.pi * v t))⁻¹
  have hv₀ : 0 < v t₀ := NNReal.coe_pos.mpr (scaledBridgeDifferenceVariance_pos ht₀ hd hd₁)
  have hD (t : ℝ) : 0 ≤ D t := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hmono (t : ℝ) (ht : t₀ ≤ t) : D t ≤ D t₀ := by
    have hv : v t₀ ≤ v t := NNReal.coe_le_coe.mpr (Real.toNNReal_mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
        (mul_nonneg hd.le (sub_nonneg.mpr hd₁.le))))
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hv (by positivity)))
  let A := (6 * D t₀) ^ 3
  let B := 2 * pinnedBridgeBinMomentConstant * (2 * t₁ / k) ^ 4
  have hA : 0 ≤ A := pow_nonneg (mul_nonneg (by norm_num) (hD t₀)) _
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) pinnedBridgeBinMomentConstant_nonneg) (by positivity)
  obtain ⟨a, ha⟩ := exists_nat_gt ((A + B) / ε)
  let n := a + 1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_succ a
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn
  have hBig : (A + B) / ε ≤ (n : ℝ) := ha.le.trans (Nat.cast_le.mpr (Nat.le_succ a))
  let m := n ^ 20
  let s := ((n : ℝ) ^ 7)⁻¹
  have hs : 0 < s := inv_pos.mpr (pow_pos hn₀ _)
  have hm : 0 < m := pow_pos (Nat.zero_lt_succ a) _
  have hkm : (0 : ℝ) < (k * m : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos i.pos hm)
  refine ⟨s, hs, ?_⟩
  intro r hr t ht
  have htpos : 0 < t := ht₀.trans_le ht.1
  have h₁ : (2 * (r + 2 * s) * D t) ^ 3 ≤ (6 * s * D t₀) ^ 3 := by
    have hNonneg : 0 ≤ r + 2 * s := by linarith only [hr.1, hs]
    have hFactor : 2 * (r + 2 * s) ≤ 6 * s := by linarith only [hr.2]
    have hLin₀ : 0 ≤ 2 * (r + 2 * s) * D t := mul_nonneg (mul_nonneg (by norm_num) hNonneg) (hD t)
    have hLin : 2 * (r + 2 * s) * D t ≤ 6 * s * D t₀ := by
      calc
        _ ≤ 6 * s * D t := mul_le_mul_of_nonneg_right hFactor (hD t)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmono t ht.1) (mul_nonneg (by norm_num) hs.le)
    exact pow_le_pow_left₀ hLin₀ hLin 3
  have h₂ : pinnedBridgeBinMomentConstant * (2 * t / (k * m : ℕ)) ^ 4 / s ^ 8 ≤
      pinnedBridgeBinMomentConstant * (2 * t₁ / (k * m : ℕ)) ^ 4 / s ^ 8 := by
    apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le 8)
    apply mul_le_mul_of_nonneg_left _ pinnedBridgeBinMomentConstant_nonneg
    exact pow_le_pow_left₀ (div_nonneg (mul_nonneg zero_le_two htpos.le) hkm.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 zero_le_two) hkm.le) 4
  have hx₁ : (m : ℝ) * (6 * s * D t₀) ^ 3 = A / n := by
    dsimp only [A, m, s]
    push_cast
    field_simp [hn₀.ne']
  have hx₂ : (m : ℝ) * (2 * (pinnedBridgeBinMomentConstant * (2 * t₁ / (k * m : ℕ)) ^ 4 / s ^ 8)) =
      B / (n : ℝ) ^ 4 := by
    dsimp only [B, m, s]
    push_cast
    field_simp [hn₀.ne', hk.ne']
  have hGeom : A / n + B / (n : ℝ) ^ 4 ≤ ε := by
    have h₀ : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
      simpa only [← pow_succ, one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hn (n := 3)) hn₀.le
    have hPart := div_le_div_of_nonneg_left hB hn₀ h₀
    calc
      _ ≤ (A + B) / n := by simpa only [add_div] using add_le_add le_rfl hPart
      _ ≤ ε := (div_le_iff₀ hn₀).mpr (by
        rw [mul_comm]
        exact (div_le_iff₀ hε).mp hBig)
  have hBin := measure_pinnedBridgeLegContact_le hm htpos hr.1 hs i j hij
  refine hBin.trans ?_
  change (m : ℝ≥0∞) * (ENNReal.ofReal ((2 * (r + 2 * s) * D t) ^ 3) +
    2 * ENNReal.ofReal (pinnedBridgeBinMomentConstant * (2 * t / (k * m : ℕ)) ^ 4 / s ^ 8)) ≤ _
  have hBound :
      (m : ℝ) * ((6 * s * D t₀) ^ 3 + 2 *
        (pinnedBridgeBinMomentConstant * (2 * t₁ / (k * m : ℕ)) ^ 4 / s ^ 8)) ≤ ε := by
    rw [mul_add, hx₁, hx₂]
    exact hGeom
  calc
    _ ≤ (m : ℝ≥0∞) * (ENNReal.ofReal ((6 * s * D t₀) ^ 3) +
        2 * ENNReal.ofReal (pinnedBridgeBinMomentConstant * (2 * t₁ / (k * m : ℕ)) ^ 4 / s ^ 8)) :=
      mul_le_mul_of_nonneg_left (add_le_add (ENNReal.ofReal_le_ofReal h₁)
        (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal h₂) zero_le)) zero_le
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast,
        show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) from by norm_num, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
        ← ENNReal.ofReal_add (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.le) (hD t₀)) 3) (by
          exact mul_nonneg (by norm_num) (div_nonneg
            (mul_nonneg pinnedBridgeBinMomentConstant_nonneg
              (pow_nonneg (div_nonneg (mul_nonneg zero_le_two (ht₀.trans_le ht₁).le) hkm.le) 4))
            (pow_nonneg hs.le 8))),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      exact ENNReal.ofReal_le_ofReal hBound

/-- Equal-phase contact tested after projecting the two lifted legs to the torus. -/
def pinnedBridgeTorusContact (L : SideLength) {k : ℕ} (t r : ℝ) (i j : Fin k) :
    Set OAI.HardSphere.Bridge.Noise :=
  {β | ∃ q : Time, torusDistance L
    (fun a ↦ ((Real.sqrt (2 * t) * β a (meshTime i q) : ℝ) : AddCircle L.val))
    (fun a ↦ ((Real.sqrt (2 * t) * β a (meshTime j q) : ℝ) : AddCircle L.val)) ≤ r}

private theorem meshTime_fin_one (s : Time) : meshTime (0 : Fin 1) s = s := by
  apply Subtype.ext
  simp [meshTime]

theorem measure_pinnedBridgeTorusContact_le (L : SideLength) {k : ℕ} {t r : ℝ}
    (ht : 0 ≤ t) (i j : Fin k) :
    OAI.HardSphere.Bridge.law (pinnedBridgeTorusContact L t r i j) ≤
      OAI.HardSphere.Bridge.law (pinnedBridgeBinContact t r i j) +
        ENNReal.ofReal (pinnedBridgeBinMomentConstant * (2 * t) ^ 4 / (L.val / 4) ^ 8) := by
  let S := {β : OAI.HardSphere.Bridge.Noise | L.val / 4 ≤ pinnedBridgeBinFluctuation t (0 : Fin 1) β}
  have hSub : pinnedBridgeTorusContact L t r i j ⊆ pinnedBridgeBinContact t r i j ∪ S := by
    rintro β ⟨q, hq⟩
    by_cases hBad : β ∈ S
    · exact Or.inr hBad
    apply Or.inl
    refine ⟨q, fun a ↦ ?_⟩
    let u := Real.sqrt (2 * t) * β a (meshTime i q)
    let w := Real.sqrt (2 * t) * β a (meshTime j q)
    let x : Torus L := fun b ↦ ((Real.sqrt (2 * t) * β b (meshTime i q) : ℝ) : AddCircle L.val)
    let y : Torus L := fun b ↦ ((Real.sqrt (2 * t) * β b (meshTime j q) : ℝ) : AddCircle L.val)
    have hGood : pinnedBridgeBinFluctuation t (0 : Fin 1) β < L.val / 4 := lt_of_not_ge hBad
    have hu := pinnedBridgeBin_eval t (0 : Fin 1) β (meshTime i q) a
    have hw := pinnedBridgeBin_eval t (0 : Fin 1) β (meshTime j q) a
    rw [meshTime_fin_one, meshTime_fin_one] at hu hw
    have hd : |u - w| ≤ L.val / 2 := by
      rw [show u - w = Real.sqrt (2 * t) * (β a (meshTime i q) - β a 0) -
        Real.sqrt (2 * t) * (β a (meshTime j q) - β a 0) by dsimp only [u, w]; ring]
      exact (abs_sub _ _).trans (by linarith only [hu, hw, hGood])
    have hh : dist (x a) (y a) = |u - w| := by
      change dist (u : AddCircle L.val) (w : AddCircle L.val) = |u - w|
      rw [dist_eq_norm, ← AddCircle.coe_sub]
      exact (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').mpr (by
        simpa only [abs_of_nonneg L.property.le] using hd)
    change |Real.sqrt (2 * t) * (β a (meshTime j q) - β a (meshTime i q))| ≤ r
    rw [mul_sub, show
      Real.sqrt (2 * t) * β a (meshTime j q) - Real.sqrt (2 * t) * β a (meshTime i q) = -(u - w) by
        dsimp only [u, w]; ring, abs_neg, ← hh]
    exact (coordinateDist_le_torusDistance L x y a).trans hq
  have hS := measure_pinnedBridgeBinFluctuation_ge ht (0 : Fin 1) (s := L.val / 4) (div_pos L.property (by norm_num))
  simp only [Nat.cast_one, div_one] at hS
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hS))

end
end BoseEinstein
