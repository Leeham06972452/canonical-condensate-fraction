import BoseEinstein.SparseProbeTiltedBathArcSplit

/-! The physical short-bin density includes intervals touching either recorded half cut. -/

namespace BoseEinstein

open MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

private theorem sparseProbe_suffix_zero (b : Box) : configurationSuffix b.particles b.side 0 = id := by
  funext ω
  apply ContinuousMap.ext
  intro u
  change ω (suffixTime 0 u) = ω u
  congr 1
  apply Subtype.ext
  change 0 + (1 - 0) * (u : ℝ) = (u : ℝ)
  ring

private theorem sparseProbe_prefix_one (b : Box) : configurationPrefix b.particles b.side 1 = id := by
  funext ω
  apply ContinuousMap.ext
  intro u
  change ω (prefixTime 1 u) = ω u
  congr 1
  apply Subtype.ext
  change (1 : ℝ) * (u : ℝ) = (u : ℝ)
  ring

/-- A positive bin has the same tilted arc law even when it starts or ends
at one of the canonical half's recorded cuts. -/
theorem map_canonicalStaticFieldTiltedLaw_positiveBin_eq_density (b : Box) (v : Interaction)
    (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (hZ : 0 < interactionPartitionFunction b v T) (branch : Bool) (a d : Time)
    (ha₁ : (a : ℝ) < 1) (hd₀ : 0 < (d : ℝ)) :
    let s := sparseProbeBathBinDuration T a d
    (canonicalStaticFieldTiltedLaw b v T w (-1)).map (fun p ↦ configurationPrefix b.particles b.side d
      (configurationSuffix b.particles b.side a (canonicalLoopHalfPath b T branch p))) =
      (freePathLaw b.particles b.side s).withDensity (sparseProbeTiltedArcDensity b v T w s (T.val⁻¹ - s)) := by
  intro s
  let t := T.val⁻¹ / 2
  let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
  let F := canonicalLoopHalfPath b T branch
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hHalf : μ.map F = (freePathLaw b.particles b.side t).withDensity (sparseProbeTiltedArcDensity b v T w t t) :=
    map_canonicalStaticFieldTiltedLaw_halfPath_eq_density b v T hw hC hZ branch
  obtain ha₀ | ha₀ := a.property.1.eq_or_lt
  · have hA : a = 0 := Subtype.ext ha₀.symm
    obtain hd₁ | hd₁ := d.property.2.eq_or_lt
    · have hD : d = 1 := Subtype.ext hd₁
      rw [hA, hD, sparseProbe_suffix_zero b, sparseProbe_prefix_one b]
      have hs : s = t := by simp [s, sparseProbeBathBinDuration, hA, hD, t]
      have hRest : T.val⁻¹ - s = t := by rw [hs]; dsimp only [t]; ring
      rw [hRest, hs]
      exact hHalf
    · rw [hA, sparseProbe_suffix_zero b]
      let r := t * (1 - (d : ℝ))
      have hs : s = t * (d : ℝ) := by simp [s, sparseProbeBathBinDuration, hA, t]
      have hs₀ := hs ▸ mul_pos ht hd₀
      have hr := mul_pos ht (sub_pos.mpr hd₁)
      have hTime : s + r = t := by rw [hs]; dsimp only [r]; ring
      have hRest : r + t = T.val⁻¹ - s := by dsimp only [t] at hTime ⊢; linarith only [hTime]
      have hD : splitTime s r hs₀ hr = d := by
        apply Subtype.ext
        change s / (s + r) = (d : ℝ)
        rw [hTime, hs]
        exact (div_eq_iff ht.ne').mpr (mul_comm _ _)
      let U := configurationPrefix b.particles b.side d
      have hU : Measurable U := (configurationPrefix_continuous _ _ _).measurable
      change μ.map (U ∘ F) = _
      rw [← Measure.map_map hU (measurable_canonicalLoopHalfPath b T branch), hHalf]
      have h := map_sparseProbeTiltedArc_prefix b v T hw hC hs₀ hr ht
      rwa [hTime, hD, hRest] at h
  · obtain hd₁ | hd₁ := d.property.2.eq_or_lt
    · have hD : d = 1 := Subtype.ext hd₁
      rw [hD, sparseProbe_prefix_one b]
      let l := t * (a : ℝ)
      have hs : s = t * (1 - (a : ℝ)) := by simp [s, sparseProbeBathBinDuration, hD, t]
      have hs₀ := hs ▸ mul_pos ht (sub_pos.mpr ha₁)
      have hl := mul_pos ht ha₀
      have hTime : l + s = t := by rw [hs]; dsimp only [l]; ring
      have hRest : l + t = T.val⁻¹ - s := by dsimp only [t] at hTime ⊢; linarith only [hTime]
      have hA : splitTime l s hl hs₀ = a := by
        apply Subtype.ext
        change l / (l + s) = (a : ℝ)
        rw [hTime]
        exact (div_eq_iff ht.ne').mpr (mul_comm _ _)
      let V := configurationSuffix b.particles b.side a
      have hV : Measurable V := (configurationSuffix_continuous _ _ _).measurable
      change μ.map (V ∘ F) = _
      rw [← Measure.map_map hV (measurable_canonicalLoopHalfPath b T branch), hHalf]
      have h := map_sparseProbeTiltedArc_suffix b v T hw hC hl hs₀ ht
      rwa [hTime, hA, hRest] at h
    · exact map_canonicalStaticFieldTiltedLaw_bin_eq_density b v T hw hC hZ branch a d ha₀ ha₁ hd₀ hd₁

end
end BoseEinstein
