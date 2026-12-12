import BoseEinstein.LocalParticleExchangeEstimates
import BoseEinstein.LocalNumberTail

/-!
# Upper occupancy bootstrapping after local exchange

The finite family indexes the nonempty unions of healing-scale grid cubes.
For each union, the enlarged region is dominated by a grid cover in the
same family. A single fixed mesh absorbs the enlarged count and gives the
coarse bound. The coarse bound can then be used at any finer mesh.
-/

namespace BoseEinstein

open Filter MeasureTheory Set

noncomputable section

private theorem exchange_cover_weight_le {h h' : ℕ} {K u E L : ℝ}
    (hK : 0 < K) (hu : 0 < u) (hE : 0 ≤ E) (hL : 1 ≤ L)
    (hCard : (h' : ℝ) ≤ L * (h : ℝ)) :
    (h' : ℝ) * K ^ 3 + E / u ≤ L * ((h : ℝ) * K ^ 3 + E / u) := by
  have hVolume := mul_le_mul_of_nonneg_right hCard (pow_nonneg hK.le 3)
  have hExcess := mul_le_mul_of_nonneg_right hL (div_nonneg hE hu.le)
  linarith only [hVolume, hExcess]

/-- A choice of mesh for the coarse absorption depending only on the
exchange and cover constants. -/
theorem exists_exchange_bootstrap_mesh {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ C * l ^ 3 * L ≤ 1 / 2 := by
  have hProduct : 0 ≤ C * L := mul_nonneg hC hL
  let denominator := 2 * (1 + C * L)
  have hDenominator : 0 < denominator := by dsimp [denominator]; linarith
  let l := 1 / denominator
  have hl : 0 < l := div_pos one_pos hDenominator
  have hl₁ : l < 1 := (div_lt_one hDenominator).2 (by dsimp [denominator]; linarith)
  have hSquare : l ^ 2 ≤ l := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hl₁.le hl.le
  have hCube : l ^ 3 ≤ l := by
    calc
      l ^ 3 = l ^ 2 * l := by ring
      _ ≤ l * l := mul_le_mul_of_nonneg_right hSquare hl.le
      _ = l ^ 2 := (pow_two l).symm
      _ ≤ l := hSquare
  have hHalf : C * L * l ≤ 1 / 2 := by
    change C * L * (1 / denominator) ≤ 1 / 2
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hDenominator).2
    dsimp [denominator]
    linarith
  refine ⟨l, hl, hl₁, ?_⟩
  calc
    C * l ^ 3 * L = C * L * l ^ 3 := by ring
    _ ≤ C * L * l := mul_le_mul_of_nonneg_left hCube hProduct
    _ ≤ 1 / 2 := hHalf

/-- The multiple-occupancy comparison at one small mesh gives `eq:coarse`.
`A * (h i * K³) / l³` bounds the particles in singly occupied subcells.
The set indexed by `cover i` covers the enlarged region counted by `nPlus i`. -/
theorem exchange_coarse_count_of_multiple {U : Type*} [Fintype U]
    (h : U → ℕ) (n nPlus multiple : U → ℝ) (cover : U → U)
    {u K E l A C L : ℝ} (hu : 0 < u) (hK : 0 < K) (hScale : u * K ^ 3 = K)
    (hE : 0 ≤ E) (hl : 0 < l) (hA : 0 ≤ A) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hSmall : C * l ^ 3 * L ≤ 1 / 2)
    (hNonempty : ∀ i, 0 < h i) (hNonneg : ∀ i, 0 ≤ n i)
    (hCover : ∀ i, (h (cover i) : ℝ) ≤ L * (h i : ℝ))
    (hDominates : ∀ i, nPlus i ≤ n (cover i))
    (hSingleton : ∀ i, n i ≤ A * ((h i : ℝ) * K ^ 3) / l ^ 3 + multiple i)
    (hExchange : ∀ i, u / l ^ 3 * multiple i ≤ C * (E + (h i : ℝ) * K / l + u * nPlus i))
    (i : U) :
    n i ≤ (2 * (A / l ^ 3 + C * l ^ 2 + C * l ^ 3)) * ((h i : ℝ) * K ^ 3 + E / u) := by
  let volume (a : U) := (h a : ℝ) * K ^ 3
  let weight (a : U) := volume a + E / u
  let coefficient := A / l ^ 3 + C * l ^ 2 + C * l ^ 3
  have hCoeff : 0 ≤ coefficient := by dsimp [coefficient]; positivity
  have hVolume (a : U) : 0 < volume a := mul_pos (Nat.cast_pos.mpr (hNonempty a)) (pow_pos hK 3)
  have hWeight (a : U) : 0 < weight a := add_pos_of_pos_of_nonneg (hVolume a) (div_nonneg hE hu.le)
  have hWeightCover (a : U) : weight (cover a) ≤ L * weight a :=
    exchange_cover_weight_le hK hu hE hL (hCover a)
  have hInequality (a : U) : n a ≤ coefficient * weight a + C * l ^ 3 * n (cover a) := by
    have hScaled : (h a : ℝ) * K = u * volume a := by
      dsimp only [volume]
      rw [mul_left_comm u, hScale]
    have hMultiple : multiple a ≤ C * (l ^ 3 * (E / u) + l ^ 2 * volume a + l ^ 3 * nPlus a) := by
      calc
        multiple a = (l ^ 3 / u) * (u / l ^ 3 * multiple a) := by
          field_simp [hu.ne', hl.ne']
        _ ≤ (l ^ 3 / u) * (C * (E + (h a : ℝ) * K / l + u * nPlus a)) :=
          mul_le_mul_of_nonneg_left (hExchange a) (by positivity)
        _ = _ := by rw [hScaled]; field_simp [hu.ne', hl.ne']
    have hVolumeWeight : volume a ≤ weight a := le_add_of_nonneg_right (div_nonneg hE hu.le)
    have hExcessWeight : E / u ≤ weight a := le_add_of_nonneg_left (hVolume a).le
    have hSingletonWeight := mul_le_mul_of_nonneg_left hVolumeWeight
      (div_nonneg hA (pow_nonneg hl.le 3))
    have hThermalWeight := mul_le_mul_of_nonneg_left hVolumeWeight (mul_nonneg hC (sq_nonneg l))
    have hExcessTerm := mul_le_mul_of_nonneg_left hExcessWeight (mul_nonneg hC (pow_nonneg hl.le 3))
    have hFeedback := mul_le_mul_of_nonneg_left (hDominates a) (mul_nonneg hC (pow_nonneg hl.le 3))
    have hSingleton' : n a ≤ (A / l ^ 3) * volume a + multiple a := by
      rw [div_mul_eq_mul_div]
      exact hSingleton a
    dsimp only [coefficient]
    linarith only [hSingleton', hMultiple, hSingletonWeight, hThermalWeight, hExcessTerm, hFeedback]
  have hAbsorb : C * l ^ 3 * L < 1 := hSmall.trans_lt (by norm_num)
  have hCoarse := exchange_coarse_count n weight cover hNonneg hWeight
    (mul_nonneg hC (pow_nonneg hl.le 3)) hAbsorb hWeightCover hInequality i
  have hBound : coefficient / (1 - C * l ^ 3 * L) ≤ 2 * coefficient := by
    apply (div_le_iff₀ (sub_pos.mpr hAbsorb)).2
    have hDenominator : 1 ≤ 2 * (1 - C * l ^ 3 * L) := by linarith only [hSmall]
    have hMul := mul_le_mul_of_nonneg_left hDenominator hCoeff
    linarith only [hMul]
  exact hCoarse.trans (mul_le_mul_of_nonneg_right hBound (hWeight i).le)

/-- A coarse count estimate bounds the enlarged-region contribution at the
energy scale `h K + E`, with only the fixed grid-cover factor. -/
theorem exchange_enlarged_count_energy_of_coarse {U : Type*}
    (h : U → ℕ) (n nPlus : U → ℝ) (cover : U → U)
    {u K E D L : ℝ} (hu : 0 < u) (hK : 0 < K) (hScale : u * K ^ 3 = K)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hL : 1 ≤ L)
    (hCover : ∀ i, (h (cover i) : ℝ) ≤ L * (h i : ℝ))
    (hDominates : ∀ i, nPlus i ≤ n (cover i))
    (hCoarse : ∀ i, n i ≤ D * ((h i : ℝ) * K ^ 3 + E / u)) (i : U) :
    u * nPlus i ≤ (D * L) * ((h i : ℝ) * K + E) := by
  have hWeightCover := exchange_cover_weight_le hK hu hE hL (hCover i)
  calc
    u * nPlus i ≤ u * (D * ((h (cover i) : ℝ) * K ^ 3 + E / u)) :=
      mul_le_mul_of_nonneg_left ((hDominates i).trans (hCoarse (cover i))) hu.le
    _ ≤ u * (D * (L * ((h i : ℝ) * K ^ 3 + E / u))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWeightCover hD) hu.le
    _ = _ := by
      have hCancel : u * (E / u) = E := by field_simp [hu.ne']
      have hScale' : u * ((h i : ℝ) * K ^ 3 + E / u) = (h i : ℝ) * K + E := by
        rw [mul_add, mul_left_comm u, hScale, hCancel]
      rw [mul_left_comm u D, mul_left_comm u L, hScale']
      ring

/-- Once `eq:coarse` is known, the weighted multiple-occupancy comparison
can use a different side `l`. No smallness relative to the cover constant
is needed for this second use of the exchange estimate. -/
theorem exchange_multiple_occupancy_of_coarse {U : Type*}
    (h : U → ℕ) (n nPlus : U → ℝ) (cover : U → U) (i : U)
    {q u K E l C D L B multiple : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hu : 0 < u) (hK : 0 < K) (hScale : u * K ^ 3 = K)
    (hi : 0 < h i) (hE : 0 ≤ E) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hBudget : q * E ≤ B * ((h i : ℝ) * K))
    (hCover : ∀ a, (h (cover a) : ℝ) ≤ L * (h a : ℝ))
    (hDominates : ∀ a, nPlus a ≤ n (cover a))
    (hCoarse : ∀ a, n a ≤ D * ((h a : ℝ) * K ^ 3 + E / u))
    (hExchange : u / l ^ 3 * multiple ≤ C * (E + (h i : ℝ) * K / l + u * nPlus i)) :
    q / ((h i : ℝ) * K ^ 3) * multiple ≤ C * ((1 + D * L) * B + 1 + D * L) * l ^ 2 := by
  have hCard : (0 : ℝ) < (h i : ℝ) := Nat.cast_pos.mpr hi
  have hVolume : 0 < (h i : ℝ) * K ^ 3 := mul_pos hCard (pow_pos hK 3)
  have hLength : 0 < (h i : ℝ) * K := mul_pos hCard hK
  have hScale' : u * ((h i : ℝ) * K ^ 3) = (h i : ℝ) * K := by
    rw [mul_left_comm u, hScale]
  exact exchange_multiple_occupancy_scaled hq hq₁ hu hLength hVolume hl hl₁ hC
    (mul_nonneg hD (zero_le_one.trans hL)) hB hScale' hBudget
    (exchange_enlarged_count_energy_of_coarse h n nPlus cover hu hK hScale hE hD hL hCover hDominates hCoarse i)
    hExchange

private theorem numberTail_zero_eq_cast (N : ℕ) : numberTail 0 N = (N : ℝ) := by
  cases N <;> simp [numberTail]

private theorem integrable_exchange_localNumber {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure (ι → X)} {Q : Set X} (hQ : MeasurableSet Q) {w : (ι → X) → ℝ}
    (hw : Integrable w μ) : Integrable (fun z ↦ (localNumber Q z : ℝ) * w z) μ := by
  simpa only [numberTail_zero_eq_cast] using integrable_numberTail_localNumber_mul hQ hw 0

/-- A measurable grid cover dominates the expected number of particles in
the enlarged region for any nonnegative integrable position density. -/
theorem exchange_integral_localNumber_mono {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure (ι → X)} {Q R : Set X} (hQ : MeasurableSet Q) (hR : MeasurableSet R)
    (hSubset : Q ⊆ R) {w : (ι → X) → ℝ} (hw : Integrable w μ) (hw₀ : 0 ≤ᵐ[μ] w) :
    (∫ z, (localNumber Q z : ℝ) * w z ∂μ) ≤ ∫ z, (localNumber R z : ℝ) * w z ∂μ := by
  apply integral_mono_ae (integrable_exchange_localNumber hQ hw) (integrable_exchange_localNumber hR hw)
  filter_upwards [hw₀] with z hz
  apply mul_le_mul_of_nonneg_right _ hz
  exact_mod_cast (Finset.card_le_card (show localCellLabels Q z ⊆ localCellLabels R z by
    intro i hi
    exact (mem_localCellLabels R z i).2 (hSubset ((mem_localCellLabels Q z i).1 hi))))

/-- A disjoint subdivision bounds the mean population by the number of
subcells plus the mean contribution from multiply occupied subcells. -/
theorem exchange_integral_localNumber_le_card_add_sum_multiple {X ι J : Type*}
    [MeasurableSpace X] [Fintype ι] [Fintype J] {μ : Measure (ι → X)}
    (Q : J → Set X) (hQ : ∀ j, MeasurableSet (Q j))
    (hDisjoint : Pairwise (fun a b ↦ Disjoint (Q a) (Q b))) {w : (ι → X) → ℝ}
    (hw : Integrable w μ) (hw₀ : 0 ≤ᵐ[μ] w) (hw₁ : ∫ z, w z ∂μ = 1) :
    (∫ z, (localNumber (⋃ j, Q j) z : ℝ) * w z ∂μ) ≤
      (Fintype.card J : ℝ) + ∑ j, ∫ z, (localMultipleCount (Q j) z : ℝ) * w z ∂μ := by
  have hIntegrable (j : J) := integrable_localMultipleCount_mul (hQ j) hw
  have hSum := integrable_finsetSum Finset.univ (fun j _ ↦ hIntegrable j)
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ hIntegrable j), ← mul_one (Fintype.card J : ℝ),
    ← hw₁, ← integral_const_mul, ← integral_add (hw.const_mul _) hSum]
  apply integral_mono_ae (integrable_exchange_localNumber (MeasurableSet.iUnion hQ) hw)
    ((hw.const_mul _).add hSum)
  filter_upwards [hw₀] with z hz
  change (localNumber (⋃ j, Q j) z : ℝ) * w z ≤
    (Fintype.card J : ℝ) * w z + ∑ j, (localMultipleCount (Q j) z : ℝ) * w z
  rw [← Finset.sum_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ hz
  exact_mod_cast localNumber_le_card_add_sum_multiple Q hDisjoint z

/-- The coarse bound for a position law with normalized density. A grid
cover supplies count domination by inclusion, and a disjoint subdivision
supplies the singleton bound by its cardinality. -/
theorem exchange_integral_coarse_count_of_multiple {X ι U : Type*}
    [MeasurableSpace X] [Fintype ι] [Fintype U] {μ : Measure (ι → X)}
    {w : (ι → X) → ℝ} (hw : Integrable w μ) (hw₀ : 0 ≤ᵐ[μ] w) (hw₁ : ∫ z, w z ∂μ = 1)
    (h : U → ℕ) (Q QPlus : U → Set X) (cover : U → U)
    (J : U → Type*) [∀ i, Fintype (J i)] (fine : ∀ i, J i → Set X)
    {u K E l A C L : ℝ} (hu : 0 < u) (hK : 0 < K) (hScale : u * K ^ 3 = K)
    (hE : 0 ≤ E) (hl : 0 < l) (hA : 0 ≤ A) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hSmall : C * l ^ 3 * L ≤ 1 / 2) (hNonempty : ∀ i, 0 < h i)
    (hQ : ∀ i, MeasurableSet (Q i)) (hQPlus : ∀ i, MeasurableSet (QPlus i))
    (hCover : ∀ i, (h (cover i) : ℝ) ≤ L * (h i : ℝ))
    (hSubset : ∀ i, QPlus i ⊆ Q (cover i))
    (hFine : ∀ i j, MeasurableSet (fine i j))
    (hDisjoint : ∀ i, Pairwise (fun a b ↦ Disjoint (fine i a) (fine i b)))
    (hUnion : ∀ i, (⋃ j, fine i j) = Q i)
    (hFineCard : ∀ i, (Fintype.card (J i) : ℝ) ≤ A * ((h i : ℝ) * K ^ 3) / l ^ 3)
    (hExchange : ∀ i, (u / l ^ 3) * (∑ j, ∫ z, (localMultipleCount (fine i j) z : ℝ) * w z ∂μ) ≤
      C * (E + (h i : ℝ) * K / l + u * (∫ z, (localNumber (QPlus i) z : ℝ) * w z ∂μ)))
    (i : U) :
    (∫ z, (localNumber (Q i) z : ℝ) * w z ∂μ) ≤
      (2 * (A / l ^ 3 + C * l ^ 2 + C * l ^ 3)) * ((h i : ℝ) * K ^ 3 + E / u) := by
  have hNonneg (a : U) : 0 ≤ ∫ z, (localNumber (Q a) z : ℝ) * w z ∂μ :=
    integral_nonneg_of_ae (hw₀.mono (fun _ hz ↦ mul_nonneg (Nat.cast_nonneg _) hz))
  refine exchange_coarse_count_of_multiple h (fun a ↦ ∫ z, (localNumber (Q a) z : ℝ) * w z ∂μ)
    (fun a ↦ ∫ z, (localNumber (QPlus a) z : ℝ) * w z ∂μ)
    (fun a ↦ ∑ j, ∫ z, (localMultipleCount (fine a j) z : ℝ) * w z ∂μ) cover
    hu hK hScale hE hl hA hC hL hSmall hNonempty hNonneg hCover
    (fun a ↦ exchange_integral_localNumber_mono (hQPlus a) (hQ (cover a)) (hSubset a) hw hw₀)
    (fun a ↦ ?_) hExchange i
  rw [← hUnion a]
  exact (exchange_integral_localNumber_le_card_add_sum_multiple (fine a) (hFine a) (hDisjoint a) hw hw₀ hw₁).trans
    (add_le_add (hFineCard a) le_rfl)

end
end BoseEinstein
