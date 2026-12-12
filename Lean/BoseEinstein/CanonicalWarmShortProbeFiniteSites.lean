import BoseEinstein.CanonicalPhysicalWarmShortProbeMoment

/-! The warm short-cycle bound in the finite-site and healing-scale geometry. -/

namespace BoseEinstein

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- A finite set of sites with sparse ball counts supplies the short-cycle
cost in the warm mark estimate. The volume factor may be enlarged to a
common scale for the other mark costs. -/
theorem CanonicalWarmShortProbeMomentBound.mgf_le_finset
    {I : Type*} {b : Box} {v : Interaction} {T : Temperature}
    {C : ℝ≥0∞} {ν κ density slope clockCap fieldCap thermal : ℝ}
    (hMoment : CanonicalWarmShortProbeMomentBound b v T C ν κ density slope clockCap fieldCap thermal)
    (J : Finset I) (z : I → Torus b.side) {D : Set (Torus b.side)} (hD : MeasurableSet D)
    {r K : ℝ} (hr : 0 < r) (hrK : r ≤ K) (hSide : 4 * K < b.side.val)
    (hGrowth : ∀ (x : Torus b.side) (R : ℝ), r ≤ R → R ≤ 4 * K →
      ((J.filter (fun i ↦ torusDistance b.side x (z i) ≤ R)).card : ℝ≥0∞) ≤
        C * ENNReal.ofReal ((R / r) ^ ν))
    (hCover : ∀ x ∈ D, ∃ i ∈ J, torusDistance b.side (z i) x ≤ κ * r)
    (hK : slope * K ^ 2 ≤ clockCap) (Q : ℕ) (hQ : (Q : ℝ) * T.val⁻¹ ≤ 4 * K ^ 2)
    {field scale : ℝ} (hField : 0 ≤ field) (hSmall : field * T.val * r ^ 2 ≤ fieldCap)
    (hThermal : 0 ≤ thermal) (hScale : density * (volume : Measure (Torus b.side)).real D ≤ scale) :
    mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) field ≤
      Real.exp (field * (thermal * scale)) := by
  let e := Fintype.equivFin (↥J)
  let z' (i : Fin (Fintype.card (↥J))) := z (e.symm i).val
  have hSparse : SparseTorusGrowth b.side z' r K C ν := by
    intro x R hLo hHi
    have hCard :
        (Finset.univ.filter (fun i ↦ torusDistance b.side x (z' i) ≤ R)).card =
          (J.filter (fun i ↦ torusDistance b.side x (z i) ≤ R)).card := by
      rw [← Finset.univ_map_equiv_to_embedding e]
      change ((Finset.univ.map e.toEmbedding).filter
        ((fun j : ↥J ↦ torusDistance b.side x (z j.val) ≤ R) ∘ e.symm)).card = _
      rw [← Finset.map_filter, Finset.card_map, Finset.univ_eq_attach,
        Finset.filter_attach (fun j ↦ torusDistance b.side x (z j) ≤ R) J,
        Finset.card_map, Finset.card_attach]
    rw [hCard]
    exact hGrowth x R hLo hHi
  have hCover' (x : Torus b.side) (hx : x ∈ D) : ∃ i, torusDistance b.side (z' i) x ≤ κ * r := by
    obtain ⟨i, hi, hNear⟩ := hCover x hx
    refine ⟨e ⟨i, hi⟩, ?_⟩
    simpa only [z', Equiv.symm_apply_apply] using hNear
  exact (hMoment z' hD hr hrK hSide hSparse hCover' hK Q hQ hField hSmall).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hScale hThermal) hField))

/-- The density-one removal slope has bounded product with the squared
healing radius, including fixed multiples of that radius. -/
theorem warmShortProbeRemovalSlope_mul_sq_le_of_healing (w : Interaction) {K a : ℝ}
    (hK : 0 ≤ K) (ha : K ≤ a * w.scatteringLength ^ (-(1 / 2 : ℝ))) :
    (108 / rescaledKineticCoefficient * w.scatteringLength) * K ^ 2 ≤
      (108 / rescaledKineticCoefficient) * a ^ 2 := by
  let u := w.scatteringLength
  have hu : 0 < u := w.scatteringLength_pos
  have hsquare : (u ^ (-(1 / 2 : ℝ))) ^ 2 = u⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    norm_num [Real.rpow_neg_one]
  calc
    _ ≤ (108 / rescaledKineticCoefficient * u) * (a * u ^ (-(1 / 2 : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK ha 2) (by positivity [rescaledKineticCoefficient_pos])
    _ = _ := by rw [mul_pow, hsquare]; field_simp [hu.ne']

/-- With the field expressed as strength divided by temperature and squared
probe radius, the smallness requirement is a bound on strength alone. -/
theorem warmShortProbe_field_bounds (T : Temperature) {r strength fieldCap : ℝ}
    (hr : 0 < r) (hStrength : 0 ≤ strength) (hCap : strength ≤ fieldCap) :
    let field := strength / (T.val * r ^ 2)
    0 ≤ field ∧ field * T.val * r ^ 2 ≤ fieldCap := by
  let d := T.val * r ^ 2
  have hD : 0 < d := mul_pos T.property (sq_pos_of_pos hr)
  refine ⟨div_nonneg hStrength hD.le, ?_⟩
  change (strength / d) * T.val * r ^ 2 ≤ fieldCap
  rw [mul_assoc, ← show d = T.val * r ^ 2 from rfl, div_mul_cancel₀ _ hD.ne']
  exact hCap

/-- The manuscript rounds the healing time in its temperature units.
At that cutoff the native heat time fits inside the sparse bridge scale. -/
theorem warmShortProbe_healingCutoff_duration_le {ρ : ℝ} (hρ : 0 < ρ) (T : Temperature)
    {K ξ : ℝ} (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 2) :
    ((2 * ⌊ξ * K ^ 2 / scaledInverseTemperature ρ T⌋₊ : ℕ) : ℝ) *
        (densityDilationTemperature hρ T).val⁻¹ ≤ 4 * K ^ 2 := by
  let β := scaledInverseTemperature ρ T
  let c := rescaledKineticCoefficient
  have hβ : 0 < β := scaledInverseTemperature_pos hρ T
  have hNative : (densityDilationTemperature hρ T).val⁻¹ ≤ β := by
    change ((β * c)⁻¹)⁻¹ ≤ β
    rw [inv_inv]
    apply mul_le_of_le_one_right hβ.le
    change (4 * Real.pi)⁻¹ ≤ 1
    exact inv_le_one_iff₀.2 (Or.inr (by linarith only [Real.pi_gt_three]))
  have hFloor := (le_div_iff₀ hβ).1
    (Nat.floor_le (show 0 ≤ ξ * K ^ 2 / β by positivity))
  have hQ : (0 : ℝ) ≤ (2 * ⌊ξ * K ^ 2 / β⌋₊ : ℕ) := Nat.cast_nonneg _
  change ((2 * ⌊ξ * K ^ 2 / β⌋₊ : ℕ) : ℝ) * (densityDilationTemperature hρ T).val⁻¹ ≤ _
  calc
    _ ≤ ((2 * ⌊ξ * K ^ 2 / β⌋₊ : ℕ) : ℝ) * β := mul_le_mul_of_nonneg_left hNative hQ
    _ ≤ 2 * (ξ * K ^ 2) := by push_cast; linarith only [hFloor]
    _ ≤ 4 * K ^ 2 := by linarith only [mul_le_mul_of_nonneg_right hξ₁ (sq_nonneg K)]

end
end BoseEinstein
