import BoseEinstein.ExchangeCoarseLocalEnergy

/-! Uniform weighted multiple counts at a freely prescribed microscopic width. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open scoped Classical

noncomputable section

/-- The rough auxiliary estimate gives a squared-width multiple-count bound
after the coarse mass estimate pays for the particles in the enlarged cells. -/
theorem exchange_weightedMultiple_le_width_sq {C D e q E N M h K u l : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (he : 0 ≤ e) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hh : 0 ≤ h) (hK : 0 < K) (hu : 0 < u) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hScale : u * K ^ 3 = K)
    (hEnergy : q * E ≤ e * h * K)
    (hCoarse : q * N ≤ D * (h * K ^ 3 + q * E / u))
    (hMultiple : u / l ^ 3 * M ≤ C * (E + h * K / l + u * N)) :
    q * M ≤ (C * (e + 1 + D * (1 + e))) * l ^ 2 * (h * K ^ 3) := by
  have hCoarse' : u * (q * N) ≤ D * ((1 + e) * h * K) := by
    calc
      _ ≤ u * (D * (h * K ^ 3 + q * E / u)) := mul_le_mul_of_nonneg_left hCoarse hu.le
      _ = D * (h * K + q * E) := by
        rw [show u * (D * (h * K ^ 3 + q * E / u)) =
          D * (h * (u * K ^ 3) + u * (q * E / u)) by ring, hScale,
          mul_div_cancel₀ _ hu.ne']
      _ ≤ D * (h * K + e * h * K) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hEnergy) hD
      _ = _ := by ring
  have hMiddle : q * (h * K / l) ≤ h * K / l :=
    mul_le_of_le_one_left (by positivity) hq₁
  have hScaled : (u / l ^ 3) * (q * M) ≤
      C * (e * h * K + h * K / l + D * ((1 + e) * h * K)) := by
    calc
      _ = q * (u / l ^ 3 * M) := by ring
      _ ≤ q * (C * (E + h * K / l + u * N)) := mul_le_mul_of_nonneg_left hMultiple hq
      _ = C * (q * E + q * (h * K / l) + u * (q * N)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hEnergy hMiddle) hCoarse') hC
  have hSmall : l ^ 3 ≤ l ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hl₁
  have hLhs : q * M * u ≤ C * ((e + 1 + D * (1 + e)) * l ^ 2 * (h * K)) := by
    have hMulBound := mul_le_mul_of_nonneg_right hScaled (pow_nonneg hl.le 3)
    rw [show u / l ^ 3 * (q * M) * l ^ 3 = q * M * u by field_simp [hl.ne']] at hMulBound
    have hFirst := mul_le_mul_of_nonneg_left hSmall (show 0 ≤ e * h * K by positivity)
    have hThird := mul_le_mul_of_nonneg_left hSmall (show 0 ≤ D * ((1 + e) * h * K) by positivity)
    calc
      _ ≤ _ := hMulBound
      _ = C * (e * h * K * l ^ 3 + h * K * l ^ 2 + D * ((1 + e) * h * K) * l ^ 3) := by
        field_simp [hl.ne']
      _ ≤ C * (e * h * K * l ^ 2 + h * K * l ^ 2 + D * ((1 + e) * h * K) * l ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hFirst le_rfl) hThird) hC
      _ = _ := by ring
  apply (mul_le_mul_iff_left₀ hu).1
  rw [show ((C * (e + 1 + D * (1 + e))) * l ^ 2 * (h * K ^ 3)) * u =
    C * ((e + 1 + D * (1 + e)) * l ^ 2 * (h * (u * K ^ 3))) by ring, hScale]
  exact hLhs

set_option maxHeartbeats 1900000 in
/-- With fixed rough and coarse constants the microscopic nominal width can
be chosen arbitrarily in (0, 1]. The constants in the multiple-count estimate
are fixed before that width and the actual periodic box are chosen. -/
theorem exists_exchangeCoarse_meshWeightedMultiple_le_of_auxiliaryEnergy
    (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x))
    {β₀ D Dcoarse e : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) (hDcoarse : 0 ≤ Dcoarse) (he : 0 ≤ e) :
    ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧
      ∀ (L H : SideLength) {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
        (ν : Measure (ι → Torus L)) (v : Interaction) {u K E β q l₀ : ℝ},
      H.val = 24 * K → 0 < u → u ≤ u₀ → u ≤ (l₀ / 2) ^ 2 →
      u * R₀ ≤ l₀ / 4 → β₀ ≤ β →
      1 ≤ K → K ≤ torusMeshWidth L m → torusMeshWidth L m ≤ 2 * K →
      u * K ^ 3 = K → 0 ≤ E → 0 ≤ q → q ≤ 1 → 0 < l₀ → l₀ ≤ 1 →
      LocalTorusComparisonProfile v f u R₀ →
      let d := torusMeshWidth L m
      let n := exchangeCoarseMeshSubdivision L m l₀
      let l := torusMeshWidth L (m * n)
      let base : Fin 3 → ℝ := fun _ ↦ (H.val - d) / 2
      ∀ (s : Finset (Child m)) (hn : 0 < n),
      let Nplus := ∫ X, (localNumber (exchangeCoarseMeshEnlarged L s K) X : ℝ) ∂ν
      let multiple := ∑ i ∈ exchangeCoarseMeshRefinement hn s,
        ∫ X, (localMultipleCount (torusMeshCell L i) X : ℝ) ∂ν
      q * E ≤ e * (s.card : ℝ) * K →
      q * Nplus ≤ Dcoarse * ((s.card : ℝ) * K ^ 3 + q * E / u) →
      (∃ auxiliary : Child m → FockSpectralTrial H v,
        (∀ i ∈ s, Summable (auxiliary i).weightedSectorEnergy) ∧
        multiple = ∑ i ∈ s, (auxiliary i).localGridMultipleCountMean base l (localSubdivisionFinset n) ∧
        (∑ i ∈ s, ((auxiliary i).localGridPairEnergyMean base l (localSubdivisionFinset n) +
          (auxiliary i).massiveReferenceDefect β u)) ≤
          D * (E + (s.card : ℝ) * K + u * Nplus)) →
      q * multiple ≤ C * l₀ ^ 2 * ((s.card : ℝ) * K ^ 3) := by
  obtain ⟨C, u₀, hC, hu₀, hMicro⟩ := exists_exchangeCoarse_auxiliaryMultiple_le
    f hf hf₀ hM hSupp hPos hβ₀ hD
  let C' := C * (e + 1 + Dcoarse * (1 + e))
  have hC' : 0 < C' := by
    dsimp only [C']
    exact mul_pos hC (by positivity)
  refine ⟨C', u₀, hC', hu₀, ?_⟩
  intro L H m _ ι _ ν v u K E β q l₀ hH hu hu' hul hRad hβ hK hWidth hWidth' hScale hE hq hq₁
    hl₀ hl₀' hProfile d n l base s hn Nplus multiple hEnergy hCoarse hAux
  obtain ⟨_, hlo, hhi, hMul⟩ := exchangeCoarseMeshSubdivision_width L hl₀
    (hl₀'.trans (hK.trans hWidth))
  have hl : 0 < l := (half_pos hl₀).trans_le hlo
  have hSmall : u ≤ l ^ 2 := hul.trans (pow_le_pow_left₀ (half_pos hl₀).le hlo 2)
  have hRange : u * R₀ ≤ l / 2 := hRad.trans (by linarith only [hlo])
  obtain ⟨auxiliary, hFinite, hPlateau, hRough⟩ := hAux
  have hRaw := hMicro s H v auxiliary hH hK hWidth' hMul hl (hhi.trans hl₀') hu hu' hSmall
    hRange hβ hScale hE (integral_nonneg fun _ ↦ Nat.cast_nonneg _) hProfile hFinite hPlateau hRough
  have h := exchange_weightedMultiple_le_width_sq hC.le hDcoarse he hq hq₁
    (Nat.cast_nonneg s.card) (zero_lt_one.trans_le hK) hu hl (hhi.trans hl₀') hScale hEnergy hCoarse hRaw
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl.le hhi 2) hC'.le) (by positivity))

end
end BoseEinstein
