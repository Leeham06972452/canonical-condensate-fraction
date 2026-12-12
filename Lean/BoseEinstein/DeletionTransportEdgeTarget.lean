import BoseEinstein.DeletionTransportRetainedGeometry
import BoseEinstein.DeletionTransportRetainedUnary

/-! # The common target density for a directed transport edge -/

namespace BoseEinstein

open GoodSiteRouting MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {I O F : Type*}

/-- The part of the source cell allowed by both incident fixed masks. -/
def deletionEdgeTargetSet (L : SideLength) {m : ℕ} (source : Child m)
    (allowed₀ allowed₁ : Set (Torus L)) : Set (Torus L) :=
  torusMeshCell L source ∩ allowed₀ ∩ allowed₁

/-- The uniform probability density on the common allowed part of the source cell. -/
def deletionEdgeTargetDensity (L : SideLength) {m : ℕ} (source : Child m)
    (allowed₀ allowed₁ : Set (Torus L)) : Torus L → ℝ :=
  deletionNormalizedDensity volume ((deletionEdgeTargetSet L source allowed₀ allowed₁).indicator
    (fun _ ↦ 1))

/-- Removing at most half the volume of the source cell leaves a probability
density bounded by `2 / r³`, supported on the common allowed region. -/
theorem deletionEdgeTargetDensity_bounds (L : SideLength) {m : ℕ} (hm : 0 < m)
    (source : Child m) {allowed₀ allowed₁ : Set (Torus L)}
    (hAllowed₀ : MeasurableSet allowed₀) (hAllowed₁ : MeasurableSet allowed₁)
    (hLoss : (volume : Measure (Torus L)).real (torusMeshCell L source \ (allowed₀ ∩ allowed₁)) ≤
      torusMeshWidth L m ^ 3 / 2) :
    let g := deletionEdgeTargetDensity L source allowed₀ allowed₁
    torusMeshWidth L m ^ 3 / 2 ≤ (volume : Measure (Torus L)).real
      (deletionEdgeTargetSet L source allowed₀ allowed₁) ∧
    Measurable g ∧ Integrable g volume ∧ (∫ x, g x) = 1 ∧
    (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 2 / torusMeshWidth L m ^ 3) ∧
    (∀ x, g x ≠ 0 → x ∈ deletionEdgeTargetSet L source allowed₀ allowed₁) := by
  intro g
  let μ : Measure (Torus L) := volume
  let A := deletionEdgeTargetSet L source allowed₀ allowed₁
  let D := torusMeshCell L source \ (allowed₀ ∩ allowed₁)
  let f := A.indicator (fun _ ↦ (1 : ℝ))
  let r := torusMeshWidth L m
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr hm)
  have hA : MeasurableSet A := ((measurableSet_torusMeshCell L source).inter hAllowed₀).inter hAllowed₁
  have hCover : torusMeshCell L source ⊆ A ∪ D := by
    intro x hx
    by_cases ha : x ∈ allowed₀ ∩ allowed₁
    · exact Or.inl ⟨⟨hx, ha.1⟩, ha.2⟩
    · exact Or.inr ⟨hx, ha⟩
  have hVol : μ.real (torusMeshCell L source) = r ^ 3 := by
    rw [measureReal_def, volume_torusMeshCell L hm, ENNReal.toReal_ofReal (pow_nonneg hr.le 3)]
  have hLower : r ^ 3 / 2 ≤ μ.real A := by
    have hSum := (measureReal_mono (μ := μ) hCover).trans (measureReal_union_le A D)
    change μ.real D ≤ r ^ 3 / 2 at hLoss
    linarith only [hSum, hVol, hLoss]
  have hZ : (∫ x, f x ∂μ) = μ.real A := by
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
  have hPos : 0 < ∫ x, f x ∂μ := hZ.symm ▸ (by positivity : 0 < r ^ 3 / 2).trans_le hLower
  refine ⟨hLower, (measurable_const.indicator hA).div_const _,
    ((integrable_const (1 : ℝ)).indicator hA).div_const _, deletionNormalizedDensity_integral hPos.ne',
    fun x ↦ div_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x) hPos.le, ?_, ?_⟩
  · intro x
    have hf : f x ≤ 1 := indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) x
    change f x / (∫ y, f y ∂μ) ≤ _
    calc
      _ ≤ 1 / (∫ y, f y ∂μ) := div_le_div_of_nonneg_right hf hPos.le
      _ ≤ 1 / (r ^ 3 / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) (hZ.symm ▸ hLower)
      _ = 2 / r ^ 3 := by rw [one_div_div]
  · intro x hx
    by_contra hn
    exact hx (by simp only [g, deletionEdgeTargetDensity, deletionNormalizedDensity,
      indicator_of_notMem hn, zero_div])

/-- If every source point lies within `6r` of each incoming anchor, only
the respective `7r` neighborhoods contribute to the total excluded volume. -/
theorem volume_deletionEdgeTargetExcluded_le_of_local_caps (L : SideLength) {m : ℕ}
    (source : Child m) (ain : Fin 2 → Torus L)
    (fixed : Fin 2 → Finset F) (center : Fin 2 → F → Torus L) {s : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ torusMeshWidth L m)
    (hNear : ∀ j x, x ∈ torusMeshCell L source → torusDistance L (ain j) x ≤ 6 * torusMeshWidth L m)
    {d : Fin 2 → ℕ} (hCount : ∀ j, ((fixed j).filter fun k ↦ torusDistance L (ain j) (center j k) ≤
      7 * torusMeshWidth L m).card ≤ d j) :
    let allowed (j : Fin 2) := deletionRetainedFixedAllowed L (fixed j) (center j) s
    (volume : Measure (Torus L)).real (torusMeshCell L source \ (allowed 0 ∩ allowed 1)) ≤
      ((d 0 + d 1 : ℕ) : ℝ) * (4 * Real.pi * s ^ 3) := by
  intro allowed
  let μ : Measure (Torus L) := volume
  let cell := torusMeshCell L source
  have hLocal (j : Fin 2) : μ.real (cell \ allowed j) ≤ (d j : ℝ) * (4 * Real.pi * s ^ 3) := by
    let nearby := (fixed j).filter fun k ↦ torusDistance L (ain j) (center j k) ≤
      7 * torusMeshWidth L m
    let excluded := ⋃ k ∈ nearby, deletionTorusExclusionBall L (center j k) s
    have hSub : cell \ allowed j ⊆ excluded := by
      intro x hx
      by_contra hn
      exact hx.2 ((mem_deletionRetainedFixedAllowed_iff_local L (fixed j) (center j) hsr
        (hNear j x hx.1)).mpr hn)
    calc
      _ ≤ μ.real excluded := measureReal_mono hSub (measure_ne_top μ excluded)
      _ ≤ ∑ k ∈ nearby, μ.real (deletionTorusExclusionBall L (center j k) s) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ nearby, 4 * Real.pi * s ^ 3 :=
        Finset.sum_le_sum (fun k _ ↦ volume_deletionTorusExclusionBall_le L (center j k) hs)
      _ = (nearby.card : ℝ) * (4 * Real.pi * s ^ 3) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hCount j)) (by positivity)
  have hCover : cell \ (allowed 0 ∩ allowed 1) ⊆ (cell \ allowed 0) ∪ (cell \ allowed 1) := by
    intro x hx
    by_cases h : x ∈ allowed 0
    · exact Or.inr ⟨hx.1, fun h' ↦ hx.2 ⟨h, h'⟩⟩
    · exact Or.inl ⟨hx.1, h⟩
  calc
    _ ≤ μ.real (cell \ allowed 0) + μ.real (cell \ allowed 1) :=
      (measureReal_mono hCover).trans (measureReal_union_le _ _)
    _ ≤ (d 0 : ℝ) * (4 * Real.pi * s ^ 3) + (d 1 : ℝ) * (4 * Real.pi * s ^ 3) :=
      add_le_add (hLocal 0) (hLocal 1)
    _ = _ := by rw [Nat.cast_add, add_mul]

/-- For the two retained labels of a directed face edge, the common target
is dominated by either actual normalized paired unary. The source is
incident label `0`'s home, and label `1` has the adjacent home. -/
theorem deletionEdgeTargetDensity_pairedUnary
    (L : SideLength) {m : ℕ} (hm : 0 < m) (home : Fin 2 → Child m)
    (hAdj : (periodicGrid m).Adj (home 0) (home 1))
    (ain aout : Fin 2 → Torus L) (ha : ∀ j, ain j ∈ torusMeshCell L (home j))
    (hRetained : ∀ j, torusDistance L (ain j) (aout j) ≤ torusMeshWidth L m)
    (p : I ≃ O) (k : I → Torus L → ℝ≥0∞) (l : O → Torus L → ℝ≥0∞) (label : Fin 2 → I)
    (hkM : ∀ j, Measurable (k (label j))) (hlM : ∀ j, Measurable (l (p (label j))))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hkU : ∀ j x, k (label j) x ≤ ENNReal.ofReal (C / torusMeshWidth L m ^ 3))
    (hlU : ∀ j x, l (p (label j)) x ≤ ENNReal.ofReal (C / torusMeshWidth L m ^ 3))
    (fixed : Fin 2 → Finset F) (center : Fin 2 → F → Torus L) {s : ℝ} (hs : 0 ≤ s)
    (hkL : ∀ j x, x ∈ deletionRetainedFixedAllowed L (fixed j) (center j) s →
      torusDistance L (ain j) x ≤ 4 * torusMeshWidth L m →
      ENNReal.ofReal (c / torusMeshWidth L m ^ 3) ≤ k (label j) x)
    (hlL : ∀ j x, x ∈ deletionRetainedFixedAllowed L (fixed j) (center j) s →
      torusDistance L (aout j) x ≤ 4 * torusMeshWidth L m →
      ENNReal.ofReal (c / torusMeshWidth L m ^ 3) ≤ l (p (label j)) x)
    (hkSupport : ∀ j x, k (label j) x ≠ 0 → torusDistance L (ain j) x ≤ 6 * torusMeshWidth L m)
    (hsr : s ≤ torusMeshWidth L m) {d : Fin 2 → ℕ}
    (hCount : ∀ j, ((fixed j).filter fun a ↦ torusDistance L (ain j) (center j a) ≤
      7 * torusMeshWidth L m).card ≤ d j)
    (hSmall : ((d 0 + d 1 : ℕ) : ℝ) * (4 * Real.pi * s ^ 3) ≤ torusMeshWidth L m ^ 3 / 2) :
    let r := torusMeshWidth L m
    let allowed (j : Fin 2) := deletionRetainedFixedAllowed L (fixed j) (center j) s
    let g := deletionEdgeTargetDensity L (home 0) (allowed 0) (allowed 1)
    let h (j : Fin 2) := deletionNormalizedDensity volume (openArmPairedUnary p (allowed j) k l (label j))
    let G₂ := max 1 (2 * deletionRetainedUnaryDensityConstant c C)
    1 ≤ G₂ ∧ Measurable g ∧ Integrable g volume ∧ (∫ x, g x) = 1 ∧
    (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 2 / r ^ 3) ∧
    (∀ j x, g x ≤ G₂ * h j x) ∧
    (∀ x, g x ≠ 0 → ∀ j, torusDistance L (ain j) x ≤ 4 * r) := by
  intro r allowed g h G₂
  let G := deletionRetainedUnaryDensityConstant c C
  have hr : 0 < r := div_pos L.property (Nat.cast_pos.mpr hm)
  have hReach (j : Fin 2) (x : Torus L) (hx : x ∈ torusMeshCell L (home 0)) :
      torusDistance L (ain j) x ≤ 4 * r ∧ torusDistance L (aout j) x ≤ 4 * r := by
    apply retainedAnchors_distance_le_of_mem_home_or_face L hm (ha j) hx _ (hRetained j)
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr hAdj.symm
  have hLoss := (volume_deletionEdgeTargetExcluded_le_of_local_caps L (home 0) ain fixed center hs hsr
      (fun j x hx ↦ (hReach j x hx).1.trans (by linarith only [hr])) hCount).trans hSmall
  obtain ⟨_, hgM, hgI, hgNorm, hg₀, hgCap, hgSupport⟩ := deletionEdgeTargetDensity_bounds L hm (home 0)
    (measurableSet_deletionRetainedFixedAllowed L (fixed 0) (center 0) s)
    (measurableSet_deletionRetainedFixedAllowed L (fixed 1) (center 1) s) hLoss
  refine ⟨le_max_left _ _, hgM, hgI, hgNorm, hg₀, hgCap, ?_, ?_⟩
  · intro j x
    have hd : d j ≤ d 0 + d 1 := by
      fin_cases j
      · exact Nat.le_add_right _ _
      · exact Nat.le_add_left _ _
    have hEach : (d j : ℝ) * (4 * Real.pi * s ^ 3) ≤ r ^ 3 / 2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)).trans hSmall
    obtain ⟨_, _, hG, _, _, _, hh₀, _, hhLower, _⟩ := deletionRetainedPairedUnary_density L hm
      (home j) (ha j) (hRetained j) p k l (label j) (hkM j) (hlM j) hc hC (hkU j) (hlU j)
      (fixed j) (center j) hs (hkL j) (hlL j) (hkSupport j) hsr (hCount j) hEach
    by_cases hx : g x = 0
    · rw [hx]
      exact mul_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) (hh₀ x)
    · have hTarget := hgSupport x hx
      obtain ⟨hin, hout⟩ := hReach j x hTarget.1.1
      have hxAllowed : x ∈ allowed j := by
        fin_cases j
        · exact hTarget.1.2
        · exact hTarget.2
      calc
        g x ≤ 2 / r ^ 3 := hgCap x
        _ = (2 * G) * (G⁻¹ / r ^ 3) := by
          have hGne : G ≠ 0 := hG.ne'
          rw [← mul_div_assoc, mul_assoc, mul_inv_cancel₀ hGne, mul_one]
        _ ≤ (2 * G) * h j x := mul_le_mul_of_nonneg_left (hhLower x hxAllowed hin hout)
          (mul_nonneg (by norm_num) hG.le)
        _ ≤ G₂ * h j x := mul_le_mul_of_nonneg_right (le_max_right _ _) (hh₀ x)
  · intro x hx j
    exact (hReach j x (hgSupport x hx).1.1).1

end
end BoseEinstein
