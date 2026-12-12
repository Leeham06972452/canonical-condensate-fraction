import BoseEinstein.DeletionTransportPairedGibbsWeight
import BoseEinstein.DeletionTransportTorusExclusions
import BoseEinstein.DeletionTransportLikelihood

/-! # Uniform density bounds for a retained pair of arms -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {I O F : Type*}

/-- Cut positions allowed by all fixed phase-zero vertices. -/
def deletionRetainedFixedAllowed (L : SideLength) (fixed : Finset F)
    (center : F → Torus L) (s : ℝ) : Set (Torus L) :=
  (⋃ j ∈ fixed, deletionTorusExclusionBall L (center j) s)ᶜ

theorem measurableSet_deletionRetainedFixedAllowed (L : SideLength) (fixed : Finset F)
    (center : F → Torus L) (s : ℝ) :
    MeasurableSet (deletionRetainedFixedAllowed L fixed center s) :=
  (MeasurableSet.biUnion fixed.countable_toSet
    (fun j _ ↦ measurableSet_deletionTorusExclusionBall L (center j) s)).compl

/-- Only fixed centers within seven mesh widths can exclude a point within
six mesh widths of the incoming anchor. -/
theorem mem_deletionRetainedFixedAllowed_iff_local (L : SideLength) (fixed : Finset F)
    (center : F → Torus L) {a x : Torus L} {s r : ℝ} (hs : s ≤ r)
    (hx : torusDistance L a x ≤ 6 * r) :
    x ∈ deletionRetainedFixedAllowed L fixed center s ↔
      x ∈ deletionRetainedFixedAllowed L
        (fixed.filter fun j ↦ torusDistance L a (center j) ≤ 7 * r) center s := by
  simp only [deletionRetainedFixedAllowed, mem_compl_iff, mem_iUnion, Finset.mem_filter]
  constructor
  · rintro h ⟨j, ⟨hj, _⟩, hex⟩
    exact h ⟨j, hj, hex⟩
  · rintro h ⟨j, hj, hex⟩
    have hDist : torusDistance L x (center j) ≤ s := by
      rw [torusDistance_comm]
      exact hex
    have hNear : torusDistance L a (center j) ≤ 7 * r :=
      (torusDistance_triangle L a x (center j)).trans (by linarith only [hx, hDist, hs])
    exact h ⟨j, ⟨hj, hNear⟩, hex⟩

/-- The fixed-center cap leaves at least half of the home cube available. -/
theorem volume_torusMeshCell_inter_deletionRetainedFixedAllowed_ge
    (L : SideLength) {m : ℕ} (hm : 0 < m) (home : Fin 3 → Fin m)
    {a : Torus L} (ha : a ∈ torusMeshCell L home) (fixed : Finset F)
    (center : F → Torus L) {s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ torusMeshWidth L m)
    {d : ℕ}
    (hCount : (fixed.filter fun j ↦ torusDistance L a (center j) ≤
      7 * torusMeshWidth L m).card ≤ d)
    (hSmall : (d : ℝ) * (4 * Real.pi * s ^ 3) ≤ torusMeshWidth L m ^ 3 / 2) :
    torusMeshWidth L m ^ 3 / 2 ≤ (volume : Measure (Torus L)).real
      (torusMeshCell L home ∩ deletionRetainedFixedAllowed L fixed center s) := by
  let r := torusMeshWidth L m
  let nearby := fixed.filter fun j ↦ torusDistance L a (center j) ≤ 7 * r
  let B := ⋃ j ∈ nearby, deletionTorusExclusionBall L (center j) s
  let A := torusMeshCell L home ∩ deletionRetainedFixedAllowed L fixed center s
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr hm)
  have hCover : torusMeshCell L home ⊆ A ∪ B := by
    intro x hx
    by_cases hAllowed : x ∈ deletionRetainedFixedAllowed L fixed center s
    · exact Or.inl ⟨hx, hAllowed⟩
    · apply Or.inr
      have hDist : torusDistance L a x ≤ 6 * r :=
        (torusDistance_le_of_mem_torusMeshCell L hm home ha hx).trans (by linarith)
      by_contra hn
      exact hAllowed ((mem_deletionRetainedFixedAllowed_iff_local L fixed center hsr hDist).mpr hn)
  have hB : (volume : Measure (Torus L)).real B ≤ r ^ 3 / 2 := by
    calc
      _ ≤ ∑ j ∈ nearby, (volume : Measure (Torus L)).real
          (deletionTorusExclusionBall L (center j) s) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ nearby, 4 * Real.pi * s ^ 3 :=
        Finset.sum_le_sum (fun j _ ↦ volume_deletionTorusExclusionBall_le L (center j) hs)
      _ = (nearby.card : ℝ) * (4 * Real.pi * s ^ 3) := by simp
      _ ≤ (d : ℝ) * (4 * Real.pi * s ^ 3) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCount) (by positivity)
      _ ≤ _ := hSmall
  have hVol : (volume : Measure (Torus L)).real (torusMeshCell L home) = r ^ 3 := by
    rw [measureReal_def, volume_torusMeshCell L hm, ENNReal.toReal_ofReal (pow_nonneg hr.le 3)]
  have hUnion := (measureReal_mono (μ := (volume : Measure (Torus L))) hCover).trans
    (measureReal_union_le A B)
  linarith only [hUnion, hVol, hB]

/-- The density constant depends on the upper and lower arm constants. -/
def deletionRetainedUnaryDensityConstant (c C : ℝ) : ℝ :=
  max (2 * C ^ 2 / c ^ 2) (864 * Real.pi * C ^ 2 / c ^ 2)

/-- The actual paired unary factor has a normalizer of order `r⁻³`.
Its normalized density has the same support in the incoming `6r` ball,
with upper and lower bounds of order `r⁻³`. The lower bound applies to
every allowed point within `4r` of both anchors. -/
theorem deletionRetainedPairedUnary_density
    (L : SideLength) {m : ℕ} (hm : 0 < m) (home : Fin 3 → Fin m)
    {ain aout : Torus L} (ha : ain ∈ torusMeshCell L home)
    (hRetained : torusDistance L ain aout ≤ torusMeshWidth L m)
    (p : I ≃ O) (k : I → Torus L → ℝ≥0∞) (l : O → Torus L → ℝ≥0∞) (a : I)
    (hkM : Measurable (k a)) (hlM : Measurable (l (p a)))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hkU : ∀ x, k a x ≤ ENNReal.ofReal (C / torusMeshWidth L m ^ 3))
    (hlU : ∀ x, l (p a) x ≤ ENNReal.ofReal (C / torusMeshWidth L m ^ 3))
    (fixed : Finset F) (center : F → Torus L) {s : ℝ} (hs : 0 ≤ s)
    (hkL : ∀ x ∈ deletionRetainedFixedAllowed L fixed center s,
      torusDistance L ain x ≤ 4 * torusMeshWidth L m →
      ENNReal.ofReal (c / torusMeshWidth L m ^ 3) ≤ k a x)
    (hlL : ∀ x ∈ deletionRetainedFixedAllowed L fixed center s,
      torusDistance L aout x ≤ 4 * torusMeshWidth L m →
      ENNReal.ofReal (c / torusMeshWidth L m ^ 3) ≤ l (p a) x)
    (hkSupport : ∀ x, k a x ≠ 0 → torusDistance L ain x ≤ 6 * torusMeshWidth L m)
    (hsr : s ≤ torusMeshWidth L m) {d : ℕ}
    (hCount : (fixed.filter fun j ↦ torusDistance L ain (center j) ≤
      7 * torusMeshWidth L m).card ≤ d)
    (hSmall : (d : ℝ) * (4 * Real.pi * s ^ 3) ≤ torusMeshWidth L m ^ 3 / 2) :
    let r := torusMeshWidth L m
    let allowed := deletionRetainedFixedAllowed L fixed center s
    let w := openArmPairedUnary p allowed k l a
    let h := deletionNormalizedDensity volume w
    let G := deletionRetainedUnaryDensityConstant c C
    (c ^ 2 / 2) / r ^ 3 ≤ (∫ x, w x) ∧
    (∫ x, w x) ≤ (864 * Real.pi * C ^ 2) / r ^ 3 ∧
    0 < G ∧ Measurable h ∧ Integrable h volume ∧ (∫ x, h x) = 1 ∧
    (∀ x, 0 ≤ h x) ∧ (∀ x, h x ≤ G / r ^ 3) ∧
    (∀ x, x ∈ allowed → torusDistance L ain x ≤ 4 * r → torusDistance L aout x ≤ 4 * r →
      G⁻¹ / r ^ 3 ≤ h x) ∧
    (∀ x, h x ≠ 0 → x ∈ allowed ∧ torusDistance L ain x ≤ 6 * r) := by
  intro r allowed w h G
  let μ : Measure (Torus L) := volume
  let A := torusMeshCell L home ∩ allowed
  let B := deletionTorusExclusionBall L ain (6 * r)
  let M := (C / r ^ 3) ^ 2
  let b := (c / r ^ 3) ^ 2
  let Z := ∫ x, w x ∂μ
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr hm)
  have hr₃ : 0 < r ^ 3 := pow_pos hr 3
  have hAllowed := measurableSet_deletionRetainedFixedAllowed L fixed center s
  have hA : MeasurableSet A := (measurableSet_torusMeshCell L home).inter hAllowed
  have hB : MeasurableSet B := measurableSet_deletionTorusExclusionBall L ain (6 * r)
  have hwM : Measurable w := (hkM.ennreal_toReal.mul hlM.ennreal_toReal).indicator hAllowed
  have hw₀ (x : Torus L) : 0 ≤ w x :=
    indicator_nonneg (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) x
  have hSupport (x : Torus L) (hx : w x ≠ 0) : x ∈ allowed ∧ x ∈ B := by
    have hxA : x ∈ allowed := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    refine ⟨hxA, hkSupport x ?_⟩
    rintro hk
    apply hx
    simp only [w, openArmPairedUnary, indicator_of_mem hxA, hk, ENNReal.toReal_zero, zero_mul]
  have hwU (x : Torus L) : w x ≤ M := by
    by_cases hx : x ∈ allowed
    · have hk := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkU x)
      have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlU x)
      rw [ENNReal.toReal_ofReal (div_nonneg hC.le hr₃.le)] at hk hl
      simpa only [w, openArmPairedUnary, indicator_of_mem hx, M, pow_two] using
        mul_le_mul hk hl ENNReal.toReal_nonneg (div_nonneg hC.le hr₃.le)
    · simpa only [w, openArmPairedUnary, indicator_of_notMem hx, M] using sq_nonneg (C / r ^ 3)
  have hwL (x : Torus L) (hx : x ∈ allowed) (hi : torusDistance L ain x ≤ 4 * r)
      (ho : torusDistance L aout x ≤ 4 * r) : b ≤ w x := by
    have hk := ENNReal.toReal_mono ((hkU x).trans_lt ENNReal.ofReal_lt_top).ne (hkL x hx hi)
    have hl := ENNReal.toReal_mono ((hlU x).trans_lt ENNReal.ofReal_lt_top).ne (hlL x hx ho)
    rw [ENNReal.toReal_ofReal (div_nonneg hc.le hr₃.le)] at hk hl
    simpa only [w, openArmPairedUnary, indicator_of_mem hx, b, pow_two] using
      mul_le_mul hk hl (div_nonneg hc.le hr₃.le) ENNReal.toReal_nonneg
  have hwI : Integrable w μ := by
    apply (integrable_const M).mono' hwM.aestronglyMeasurable
    exact ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hw₀ x)]; exact hwU x
  have hZL : (c ^ 2 / 2) / r ^ 3 ≤ Z := by
    calc
      _ = b * (r ^ 3 / 2) := by dsimp only [b]; field_simp
      _ ≤ b * μ.real A := mul_le_mul_of_nonneg_left
        (volume_torusMeshCell_inter_deletionRetainedFixedAllowed_ge L hm home ha
          fixed center hs hsr hCount hSmall) (sq_nonneg _)
      _ = ∫ x, A.indicator (fun _ ↦ b) x ∂μ := by
        rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]
      _ ≤ Z := by
        apply integral_mono ((integrable_const b).indicator hA) hwI
        intro x
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx]
          have hin := torusDistance_le_of_mem_torusMeshCell L hm home ha hx.1
          have hout := torusDistance_triangle L aout ain x
          rw [torusDistance_comm L aout ain] at hout
          exact hwL x hx.2 (by linarith) (by linarith)
        · rw [indicator_of_notMem hx]
          exact hw₀ x
  have hZU : Z ≤ (864 * Real.pi * C ^ 2) / r ^ 3 := by
    calc
      Z ≤ ∫ x, B.indicator (fun _ ↦ M) x ∂μ := by
        apply integral_mono hwI ((integrable_const M).indicator hB)
        intro x
        by_cases hx : x ∈ B
        · rw [indicator_of_mem hx]
          exact hwU x
        · rw [indicator_of_notMem hx]
          exact le_of_eq (by by_contra! hn; exact hx (hSupport x hn).2)
      _ = M * μ.real B := by rw [integral_indicator_const _ hB, smul_eq_mul, mul_comm]
      _ ≤ M * (4 * Real.pi * (6 * r) ^ 3) := mul_le_mul_of_nonneg_left
        (volume_deletionTorusExclusionBall_le L ain (by positivity)) (sq_nonneg _)
      _ = _ := by dsimp only [M]; field_simp; ring
  have hPos : 0 < Z := (by positivity : 0 < (c ^ 2 / 2) / r ^ 3).trans_le hZL
  have hG₁ : 2 * C ^ 2 / c ^ 2 ≤ G := le_max_left ..
  have hG₂ : 864 * Real.pi * C ^ 2 / c ^ 2 ≤ G := le_max_right ..
  have hG : 0 < G := (by positivity : 0 < 2 * C ^ 2 / c ^ 2).trans_le hG₁
  refine ⟨hZL, hZU, hG, hwM.div_const _, hwI.div_const _, deletionNormalizedDensity_integral hPos.ne',
    fun x ↦ div_nonneg (hw₀ x) hPos.le, ?_, ?_, ?_⟩
  · intro x
    change w x / Z ≤ _
    calc
      _ ≤ M / Z := div_le_div_of_nonneg_right (hwU x) hPos.le
      _ ≤ M / ((c ^ 2 / 2) / r ^ 3) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hZL
      _ = (2 * C ^ 2 / c ^ 2) / r ^ 3 := by dsimp only [M]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hG₁ hr₃.le
  · intro x hx hi ho
    change _ ≤ w x / Z
    calc
      _ ≤ ((864 * Real.pi * C ^ 2 / c ^ 2)⁻¹) / r ^ 3 :=
        div_le_div_of_nonneg_right (inv_anti₀ (by positivity) hG₂) hr₃.le
      _ = b / ((864 * Real.pi * C ^ 2) / r ^ 3) := by
        dsimp only [b]
        field_simp [Real.pi_ne_zero]
      _ ≤ b / Z := div_le_div_of_nonneg_left (sq_nonneg _) hPos hZU
      _ ≤ _ := div_le_div_of_nonneg_right (hwL x hx hi ho) hPos.le
  · intro x hx
    exact hSupport x (fun hw ↦ hx (by simp only [h, deletionNormalizedDensity, hw, zero_div]))

end
end BoseEinstein
