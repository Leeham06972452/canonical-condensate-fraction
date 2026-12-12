import BoseEinstein.SharpScatteringErrorAbsorption

/-!
# Combination of sharp scattering with the ideal energy defect
-/

namespace BoseEinstein

open Set

noncomputable section

/-- The loss from freezing the low wave in the potential and then restoring
it in the annulus average. G and H are the integrated gradient and Hessian
moment combinations before the Sobolev radius factor. -/
def sharpScatteringReplacementError (ε S q r₀ a l G H : ℝ) : ℝ :=
  ((1 - ε) / ε) * (q * r₀ ^ 2 * (S / l ^ 3 * G) +
    (1 - ε) * a * l ^ 4 * (S / l ^ 3 * H))

/-- Scalar form of the two replacement estimates, uniform in the local
radius. Q, R and A bound the potential mass, range and scattering length
after division by the dilute parameter. -/
theorem exists_sharpScattering_replacementError_le {ε S Q R A M : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {u l V q r₀ a G H : ℝ}, 0 < u → 0 < l → 0 ≤ V →
      0 ≤ q → q ≤ Q * u → 0 ≤ r₀ → r₀ ≤ R * u → 0 ≤ a → a ≤ A * u →
      G ≤ M * V → H ≤ M * V →
      sharpScatteringReplacementError ε S q r₀ a l G H ≤ C * V * (u * l + u ^ 3 / l ^ 3) := by
  let c := (1 - ε) / ε
  let C₁ := c * (Q * R ^ 2 * (S * M))
  let C₂ := c * ((1 - ε) * A * (S * M))
  have hd : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2.le
  have hc : 0 ≤ c := div_nonneg hd hε.1.le
  have hC₁ : 0 ≤ C₁ :=
    mul_nonneg hc (mul_nonneg (mul_nonneg hQ (pow_nonneg hR 2)) (mul_nonneg hS hM))
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨1 + C₁ + C₂, by positivity, ?_⟩
  intro u l V q r₀ a G H hu hl hV hq₀ hq hr₀₀ hr₀ ha₀ ha hG hH
  have hRange : q * r₀ ^ 2 ≤ Q * R ^ 2 * u ^ 3 := by
    calc
      _ ≤ (Q * u) * (R * u) ^ 2 :=
        mul_le_mul hq (pow_le_pow_left₀ hr₀₀ hr₀ 2) (sq_nonneg _) (mul_nonneg hQ hu.le)
      _ = _ := by ring
  have hLength : (1 - ε) * a * l ^ 4 ≤ (1 - ε) * (A * u) * l ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hd) (by positivity)
  have hSob : 0 ≤ S / l ^ 3 := div_nonneg hS (by positivity)
  have hMV : 0 ≤ S / l ^ 3 * (M * V) := mul_nonneg hSob (mul_nonneg hM hV)
  have hFirst : q * r₀ ^ 2 * (S / l ^ 3 * G) ≤
      Q * R ^ 2 * u ^ 3 * (S / l ^ 3 * (M * V)) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG hSob)
      (mul_nonneg hq₀ (sq_nonneg _))).trans (mul_le_mul_of_nonneg_right hRange hMV)
  have hSecond : (1 - ε) * a * l ^ 4 * (S / l ^ 3 * H) ≤
      (1 - ε) * (A * u) * l ^ 4 * (S / l ^ 3 * (M * V)) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH hSob)
      (mul_nonneg (mul_nonneg hd ha₀) (by positivity))).trans
      (mul_le_mul_of_nonneg_right hLength hMV)
  calc
    sharpScatteringReplacementError ε S q r₀ a l G H ≤
        c * (Q * R ^ 2 * u ^ 3 * (S / l ^ 3 * (M * V)) +
          (1 - ε) * (A * u) * l ^ 4 * (S / l ^ 3 * (M * V))) :=
      mul_le_mul_of_nonneg_left (add_le_add hFirst hSecond) hc
    _ = C₁ * V * (u ^ 3 / l ^ 3) + C₂ * V * (u * l) := by
      dsimp only [C₁, C₂]
      field_simp [hl.ne']
    _ ≤ (1 + C₁ + C₂) * V * (u ^ 3 / l ^ 3) + (1 + C₁ + C₂) * V * (u * l) := by
      apply add_le_add <;> apply mul_le_mul_of_nonneg_right _ (by positivity) <;>
        apply mul_le_mul_of_nonneg_right _ hV <;> linarith only [hC₁, hC₂]
    _ = _ := by ring

set_option maxHeartbeats 750000 in
/-- A summed sharp scattering estimate with the Sobolev replacement errors
implies the corresponding bound with only the ideal defect and interaction
on the energy side. The high-mode pressure and both replacement errors
are absorbed in the same uniform dilute loss. -/
theorem exists_sharpScattering_le_defect_add_interaction {β₀ D ε S Q R A : ℝ}
    (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hε : ε ∈ Ioo (0 : ℝ) 1) (hS : 0 ≤ S)
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    ∃ C > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ (L : SideLength) (v : Interaction)
      (s : FockSpectralTrial L v) {u β m l q r₀ a G H obs W : ℝ},
      1 ≤ L.val → 0 < u → u ≤ u₀ → β₀ ≤ β → 0 < m → u ≤ l → l ≤ 1 →
      Summable s.weightedSectorEnergy → s.massiveReferenceDefect β m ≤ D * u * L.val ^ 3 →
      0 ≤ q → q ≤ Q * u → 0 ≤ r₀ → r₀ ≤ R * u → 0 ≤ a → a ≤ A * u →
      G ≤ sharpScatteringWeightedMoment s u l 0 → H ≤ sharpScatteringWeightedMoment s u l 1 →
      (1 - ε) ^ 2 * a * obs - sharpScatteringReplacementError ε S q r₀ a l G H ≤
        (1 - ε) * s.modeExpectation (highMomentumKinetic L (-Real.log u)) + W →
      (1 - ε) ^ 2 * a * obs - C * L.val ^ 3 * (u * l + u ^ 3 / l ^ 3) ≤
        s.massiveReferenceDefect β m + W := by
  obtain ⟨M, hM, u₁, hu₁, hMoment⟩ := exists_sharpScattering_weightedMoments_le_volume hβ₀ hD
  obtain ⟨C₁, hC₁, hErr⟩ := exists_sharpScattering_replacementError_le hε hS hQ hR hA hM.le
  obtain ⟨C₂, hC₂, u₂, hu₂, hHigh⟩ := exists_fock_highMomentumKinetic_le_defect hβ₀ hε.1 hε.2.le
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, min u₁ u₂, lt_min hu₁ hu₂, ?_⟩
  intro L v s u β m l q r₀ a G H obs W hL hu hu₀ hβ hm hul hl₁ hE hDef hq₀ hq hr₀₀ hr₀ ha₀ ha hG hH hLocal
  have hl := hu.trans_le hul
  have hM' (j : ℕ) (hj : j ≤ 1) := hMoment L v s hL hu (hu₀.trans (min_le_left _ _)) hβ hm hl hl₁ hE hDef j hj
  have hReplace := hErr hu hl (pow_nonneg L.property.le 3) hq₀ hq hr₀₀ hr₀ ha₀ ha
    (hG.trans (hM' 0 (by decide))) (hH.trans (hM' 1 (by decide)))
  have hK := hHigh L v s hL hu (hu₀.trans (min_le_right _ _)) hβ hm hE
  have hP : C₂ * u ^ 2 * L.val ^ 3 ≤ C₂ * L.val ^ 3 * (u * l + u ^ 3 / l ^ 3) := by
    calc
      _ = C₂ * L.val ^ 3 * (u * u) := by ring
      _ ≤ C₂ * L.val ^ 3 * (u * l + u ^ 3 / l ^ 3) := by
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hul hu.le).trans (le_add_of_nonneg_right (by positivity)))
          (by positivity)
  linarith only [hLocal, hK, hReplace, hP]

end
end BoseEinstein
