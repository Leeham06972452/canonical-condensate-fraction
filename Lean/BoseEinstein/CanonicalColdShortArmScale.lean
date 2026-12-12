import BoseEinstein.CanonicalSubperiodColdShortageWitness

/-! A uniform short physical duration absorbs the cold diameter loss. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting GoodSiteWitness OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

/-- For a positive quota per unit volume, one constant bounds the ratio
of the arm duration to the squared mesh width in every finite volume. -/
theorem exists_canonicalColdShortArmScale {c K D q : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hD : 0 ≤ D) (hq : 0 < q) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ {radius r : ℝ}, 0 < radius → 0 < r → r ≤ t₀ * radius ^ 2 →
      D * (Real.exp 4 - 1) * (radius / 2) ^ 3 * K * Real.exp (-c * (radius / 16) ^ 2 / r) ≤
        q * radius ^ 3 := by
  let H := D * (Real.exp 4 - 1) * K / 8
  have hH : 0 ≤ H := by dsimp only [H]; exact div_nonneg (mul_nonneg (mul_nonneg hD
    (sub_nonneg.mpr (Real.one_le_exp (by norm_num)))) hK) (by norm_num)
  let t₀ := q * c / (256 * (H + 1))
  have ht₀ : 0 < t₀ := by dsimp only [t₀]; positivity
  refine ⟨t₀, ht₀, fun {radius r} hRadius hr hTime ↦ ?_⟩
  let x := c * (radius / 16) ^ 2 / r
  have hx : 0 < x := by dsimp only [x]; positivity
  have hExp : Real.exp (-x) ≤ 1 / x := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hx ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x))
  have hRatio : 1 / x ≤ q / (H + 1) := by
    rw [show 1 / x = 256 * r / (c * radius ^ 2) by
      dsimp only [x]
      field_simp [hc.ne', hRadius.ne', hr.ne']
      ring]
    apply (div_le_iff₀ (mul_pos hc (sq_pos_of_pos hRadius))).mpr
    have h := mul_le_mul_of_nonneg_left hTime (by norm_num : (0 : ℝ) ≤ 256)
    convert h using 1
    dsimp only [t₀]
    field_simp [show H + 1 ≠ 0 by positivity]
  calc
    _ = H * Real.exp (-x) * radius ^ 3 := by
      rw [show -c * (radius / 16) ^ 2 / r = -x by dsimp only [x]; ring]
      dsimp only [H]
      ring
    _ ≤ H * (q / (H + 1)) * radius ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hExp.trans hRatio) hH) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity : 0 < H + 1)).mpr (by nlinarith)

set_option maxHeartbeats 1200000 in
/-- For any uniform parent factorial prefactor and positive quota density,
one allowed duration ratio gives the actual cold witness shortage base. -/
theorem exists_measure_subperiodWitness_shortage_le_cold_of_duration {D q : ℝ}
    (hD : 0 ≤ D) (hq : 0 < q) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature),
      0 < interactionPartitionFunction b (.hardSphere a) T → ∀ {l r : ℝ},
      0 < l → (hr : 0 < r) → l + r = T.val⁻¹ / 2 → ∀ {m : ℕ}, 0 < m →
      ∀ (V : Finset GoodSiteWitness.Position) (hValid : ∀ w ∈ V, ∀ j, w j < m)
        (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ),
      radius = torusMeshWidth b.side m → radius / 8 < b.side.val / 2 → r ≤ t₀ * radius ^ 2 →
      (∀ k, canonicalHalfFactorialPathMeasure b (.hardSphere a) T k ≤
        ENNReal.ofReal D ^ k • freePathLaw k b.side (T.val⁻¹ / 2)) →
      (∃ η : Torus b.side → ℝ, Measurable η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∉ ⋃ j ∈ subperiodWitnessSites V hValid, torusTrimmedMeshCell b.side j (1 / 4), η x = 0) ∧
        (∫ X, Real.exp (-cutFieldSum b (fun x ↦ η x ^ 2) X) ∂canonicalCutLaw b (.hardSphere a) T) ≤
          Real.exp (-(V.card : ℝ) * (3 * (q * radius ^ 3)))) →
      canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr
        {p | ∀ w ∈ V, subperiodFineSiteTest (m := m)
          (canonicalSubperiodSiteShortageFailure b r radius regularity clearance anchorCap visitorCap
            (q * radius ^ 3)) p w} ≤ ENNReal.ofReal (3 * Real.exp (-(q * radius ^ 3))) ^ V.card := by
  obtain ⟨c, K, hc, hK, hShortage⟩ := exists_measure_subperiodWitness_shortage_le_cold
  obtain ⟨t₀, ht₀, hSmall⟩ := exists_canonicalColdShortArmScale hc hK hD hq
  refine ⟨t₀, ht₀, ?_⟩
  intro b a T hZ l r hl hr ht m hm V hValid radius regularity clearance anchorCap visitorCap
    hWidth hSide hTime hDom hLaplace
  have hRadius : 0 < radius := by rw [hWidth, torusMeshWidth]; exact div_pos b.side.property (by exact_mod_cast hm)
  exact hShortage b a T hZ hl hr ht hm V hValid radius regularity clearance (q * radius ^ 3) D anchorCap
    visitorCap hWidth hSide hD hDom (hSmall hRadius hr hTime) hLaplace

end
end BoseEinstein
