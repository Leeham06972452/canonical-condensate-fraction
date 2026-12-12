import BoseEinstein.ExchangeCoarsePhysicalMesh
import BoseEinstein.CanonicalExchangeMultipleDefect
import BoseEinstein.ExchangeFillingScaleWave
import BoseEinstein.LocalNumberTailFockGrid
import BoseEinstein.TrialUpperEnergy

/-! Local exchange energy inputs for the physical coarse upper count. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting
open scoped Classical

noncomputable section

/-- With the auxiliary output evaluated by its ideal massive energy, the
centered joint exchange bound pays for the actual reference defects and
the physical pair-energy saving. -/
theorem FockSpectralTrial.exchangeCoarse_massiveDefect_add_saved_le
    {I : Type*} {L H : SideLength} {v w : Interaction} (physicalOut : FockSpectralTrial L v)
    (j : ℕ) (cells : Finset I) (auxiliary : I → FockSpectralTrial H w)
    (wDiscard : I → Interaction) (discarded : ∀ i, FockSpectralTrial H (wDiscard i))
    {β u F N slope μ Fin Ain Nin E localCount cost saved : ℝ}
    (hβ : 0 < β) (hu : 0 < u) (huβ : u ≤ β) (hj : (j : ℝ) ≤ N) (hμ : slope + u ^ 2 ≤ μ)
    (hPhysical : Summable physicalOut.weightedSectorEnergy)
    (hAux : ∀ i ∈ cells, Summable (auxiliary i).weightedSectorEnergy)
    (hDiscard : ∀ i ∈ cells, Summable (discarded i).weightedSectorEnergy)
    (hLocal : (∑' n, physicalOut.numberWeight n * |(n : ℝ) - j|) ≤ localCount)
    (hSupport : ∀ n, 0 < physicalOut.numberWeight n →
      F + slope * ((n : ℝ) - N) - u ^ 2 * |(n : ℝ) - N| ≤
        rescaledKineticCoefficient * canonicalFreeEnergy ⟨n, L⟩ v
          ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩)
    (hExcess : Fin - F + μ * (N - j) ≤ E)
    (hInputIdeal : Ain + u * Nin = -(cells.card : ℝ) * (massiveIdealLogPartition H β u / β))
    (hNumber : physicalOut.meanParticles + (∑ i ∈ cells, (auxiliary i).meanParticles) +
      (∑ i ∈ cells, (discarded i).meanParticles) = j + Nin)
    (hBalance : physicalOut.rescaledFreeEnergy hβ +
      (∑ i ∈ cells, ((auxiliary i).rescaledFreeEnergy hβ - (auxiliary i).rescaledEnergyAboveKinetic)) +
      (∑ i ∈ cells, (discarded i).rescaledFreeEnergy hβ) + saved ≤ Fin + Ain + cost) :
    (∑ i ∈ cells, (auxiliary i).massiveReferenceDefect β u) + saved ≤
      E + u ^ 2 * localCount + (Real.log (1 + localCount) + (1 + 2 * Real.log 2)) / β + cost +
        (u⁻¹ + slope) * (∑ i ∈ cells, (discarded i).meanParticles) +
        exchangeDiscardPressureBound cells (fun _ ↦ H) β u +
        (slope + u) * ((∑ i ∈ cells, (auxiliary i).meanParticles) - Nin) := by
  have hCentered := physicalOut.exchangeCenteredAuxiliaryFreeEnergy_le_with_discarded j cells
    (fun _ ↦ H) wDiscard discarded hβ hu huβ hj hμ hPhysical hDiscard hLocal hSupport
    hExcess hNumber hBalance
  have hPoint (i : I) (hi : i ∈ cells) : (auxiliary i).massiveReferenceDefect β u =
      ((auxiliary i).rescaledFreeEnergy hβ - (auxiliary i).rescaledEnergyAboveKinetic) +
        u * (auxiliary i).meanParticles + massiveIdealLogPartition H β u / β := by
    linarith only [(auxiliary i).massiveReferenceDefect_add_energyAboveKinetic hβ (hAux i hi) (m := u)]
  have hSum := Finset.sum_congr rfl hPoint
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hSum
  linarith only [hCentered, hSum, hInputIdeal]

private theorem exchangeCoarse_log_localCount_le {h K u localCount n B : ℝ}
    (hh : 1 ≤ h) (hK : 1 ≤ K) (hScale : u * K ^ 3 = K)
    (hCount₀ : 0 ≤ localCount) (hn : 0 ≤ n) (hB : 0 ≤ B)
    (hCount : localCount ≤ B * (h * K ^ 3 + n)) :
    Real.log (1 + localCount) ≤ (B + 4) * (h * K) + u * n := by
  let V := h * K ^ 3
  let H := h * K
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hh hK
  have hV : 1 ≤ V := one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ hK)
  have hV₀ : 0 < V := zero_lt_one.trans_le hV
  have hW : 0 < (B + 1) * V := mul_pos (by positivity) hV₀
  have hTail : 0 < 1 + n / V := by positivity
  have hScale' : u * V = H := by unfold V H; rw [mul_left_comm u, hScale]
  have hCompare : 1 + localCount ≤ ((B + 1) * V) * (1 + n / V) := by
    have he : ((B + 1) * V) * (1 + n / V) = B * (V + n) + V + n := by
      field_simp [hV₀.ne']
      ring
    rw [he]
    linarith only [hV, hn, hCount]
  have hSmall : n / V ≤ u * n := by
    apply (div_le_iff₀ hV₀).mpr
    rw [mul_right_comm u n V, hScale']
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hH hn
  have hLogW : Real.log ((B + 1) * V) ≤ (B + 4) * H := by
    have hh₀ := zero_lt_one.trans_le hh
    have hK₀ := zero_lt_one.trans_le hK
    have hLogB := Real.log_le_sub_one_of_pos (show 0 < B + 1 by positivity)
    have hLogh := Real.log_le_sub_one_of_pos hh₀
    have hLogK := Real.log_le_sub_one_of_pos hK₀
    have hhH : h ≤ H := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hK hh₀.le
    have hKH : K ≤ H := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hK₀.le
    have hBH : B ≤ B * H := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hH hB
    rw [Real.log_mul (by positivity : B + 1 ≠ 0) hV₀.ne']
    unfold V
    rw [Real.log_mul hh₀.ne' (pow_ne_zero _ hK₀.ne'), Real.log_pow]
    norm_num
    linarith only [hLogB, hLogh, hLogK, hhH, hKH, hBH]
  calc
    _ ≤ Real.log (((B + 1) * V) * (1 + n / V)) := Real.log_le_log (by positivity) hCompare
    _ = Real.log ((B + 1) * V) + Real.log (1 + n / V) := Real.log_mul hW.ne' hTail.ne'
    _ ≤ _ := add_le_add hLogW (by linarith only [Real.log_le_sub_one_of_pos hTail, hSmall])

/-- The actual local kinetic, screening, number, and ideal-pressure costs
give the manuscript's rough auxiliary energy budget at the coarse scale. -/
theorem exchangeCoarse_rough_le_of_localCosts {βstar B S : ℝ} (hβstar : 0 < βstar)
    (hB : 0 ≤ B) (hS : 0 ≤ S) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {I : Type*} (cells : Finset I) (H : SideLength)
      {β u K E localCount n cost discarded slope change : ℝ},
      cells.Nonempty → H.val = 24 * K → βstar ≤ β → 0 < u → u ≤ 1 → 1 ≤ K → u * K ^ 3 = K →
      0 ≤ E → 0 ≤ localCount → 0 ≤ n → 0 ≤ discarded → |slope| ≤ S * u →
      localCount ≤ B * ((cells.card : ℝ) * K ^ 3 + n) →
      |change| ≤ B * ((cells.card : ℝ) * K ^ 3 + n) →
      cost ≤ B * u * ((cells.card : ℝ) * K ^ 3 + n) →
      discarded ≤ B * u ^ 3 * ((cells.card : ℝ) * K ^ 3 + n) →
      E + u ^ 2 * localCount + (Real.log (1 + localCount) + (1 + 2 * Real.log 2)) / β + cost +
        (u⁻¹ + slope) * discarded + exchangeDiscardPressureBound cells (fun _ ↦ H) β u + (slope + u) * change ≤
        D * (E + (cells.card : ℝ) * K + u * n) := by
  let P := 24 ^ 3 * (8 / βstar ^ 3 * (βstar ^ (-(3 / 2 : ℝ)) + 52))
  let G := 2 * B + (B + 8) / βstar + 2 * ((1 + S) * B) + P
  have hP : 0 ≤ P := by unfold P; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  refine ⟨1 + G, by positivity, ?_⟩
  intro I cells H β u K E localCount n cost discarded slope change
    hCells hH hβ hu hu₁ hK hScale hE hLocal₀ hn hDiscard hSlope hLocal hChange hCost hScreen
  let h : ℝ := cells.card
  let V := h * K ^ 3 + n
  let J := h * K + u * n
  have hh : 1 ≤ h := by
    change (1 : ℝ) ≤ (cells.card : ℝ)
    exact_mod_cast Nat.succ_le_of_lt hCells.card_pos
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hJ : 1 ≤ J := (one_le_mul_of_one_le_of_one_le hh hK).trans (le_add_of_nonneg_right (by positivity))
  have hScale' : u * V = J := by unfold V J; rw [mul_add, mul_left_comm u, hScale]
  have hLocal' : u ^ 2 * localCount ≤ B * J := by
    calc
      _ ≤ u * localCount := by gcongr; simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hu₁ hu.le
      _ ≤ u * (B * V) := mul_le_mul_of_nonneg_left hLocal hu.le
      _ = _ := by rw [mul_left_comm u, hScale']
  have hEntropy : (Real.log (1 + localCount) + (1 + 2 * Real.log 2)) / β ≤ (B + 8) / βstar * J := by
    have hLog := exchangeCoarse_log_localCount_le hh hK hScale hLocal₀ hn hB hLocal
    have hTwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hBound : Real.log (1 + localCount) + (1 + 2 * Real.log 2) ≤ (B + 8) * J := by
      have hLen : h * K ≤ J := le_add_of_nonneg_right (by positivity)
      have hNumber : u * n ≤ J := le_add_of_nonneg_left (by positivity : 0 ≤ h * K)
      linarith only [hLog, hTwo, hJ, hNumber, mul_le_mul_of_nonneg_left hLen (by positivity : 0 ≤ B + 4)]
    calc
      _ ≤ ((B + 8) * J) / β := div_le_div_of_nonneg_right hBound (hβstar.trans_le hβ).le
      _ ≤ ((B + 8) * J) / βstar := div_le_div_of_nonneg_left (by positivity) hβstar hβ
      _ = _ := by ring
  have hCost' : cost ≤ B * J := hCost.trans_eq (by rw [mul_assoc B, hScale'])
  have hDiscard' : (u⁻¹ + slope) * discarded ≤ ((1 + S) * B) * J := by
    have hInv : u ≤ u⁻¹ := hu₁.trans ((one_le_inv₀ hu).mpr hu₁)
    have hPrice : u⁻¹ + slope ≤ (1 + S) * u⁻¹ := by
      linarith only [(le_abs_self slope).trans hSlope, mul_le_mul_of_nonneg_left hInv hS,
        show (1 + S) * u⁻¹ = u⁻¹ + S * u⁻¹ by ring]
    calc
      _ ≤ ((1 + S) * u⁻¹) * (B * u ^ 3 * V) := mul_le_mul hPrice hScreen hDiscard (by positivity)
      _ = ((1 + S) * B) * (u ^ 2 * V) := by field_simp [hu.ne']
      _ ≤ ((1 + S) * B) * (u * V) := by
        gcongr
        simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hu₁ hu.le
      _ = _ := by rw [hScale']
  have hPressure : exchangeDiscardPressureBound cells (fun _ ↦ H) β u ≤ P * J := by
    have hH₁ : 1 ≤ H.val := by linarith only [hH, hK]
    have hPos : 0 < u * (h * H.val ^ 3) :=
      mul_pos hu (mul_pos (zero_lt_one.trans_le hh) (pow_pos H.property _))
    have hAtScale := (div_le_iff₀ hPos).mp (exchangeFilling_discardPressure_normalized_le cells H
      hCells.card_pos hH₁ hβstar hβ hu)
    have hHV : u * (h * H.val ^ 3) = 24 ^ 3 * (h * K) := by
      rw [hH, mul_pow, mul_left_comm h, ← mul_assoc u, mul_comm u (24 ^ 3), mul_assoc,
        mul_left_comm u h, hScale]
    have hCap : (8 / βstar ^ 3 * (βstar ^ (-(3 / 2 : ℝ)) + 52)) * u * (u * (h * H.val ^ 3)) =
        P * u * (h * K) := by rw [hHV]; unfold P; ring
    refine hAtScale.trans (hCap.le.trans ?_)
    have hLess : P * u ≤ P := mul_le_of_le_one_right hP hu₁
    exact mul_le_mul hLess (le_add_of_nonneg_right (by positivity : 0 ≤ u * n)) (by positivity) hP
  have hChange' : (slope + u) * change ≤ ((1 + S) * B) * J := by
    have hAbs : |slope + u| ≤ (1 + S) * u := by
      have h := abs_add_le slope u
      rw [abs_of_pos hu] at h
      linarith only [h, hSlope]
    calc
      _ ≤ |slope + u| * |change| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ ((1 + S) * u) * (B * V) := mul_le_mul hAbs hChange (abs_nonneg _) (by positivity)
      _ = _ := by rw [← hScale']; ring
  calc
    _ ≤ E + G * J := by unfold G; linarith only [hLocal', hEntropy, hCost', hDiscard', hPressure, hChange']
    _ ≤ _ := by
      have hGE := mul_nonneg hG hE
      have hJ₀ := zero_le_one.trans hJ
      change E + G * J ≤ (1 + G) * (E + h * K + u * n)
      rw [add_assoc]
      nlinarith only [hGE, hJ₀]

private theorem exchangeCoarse_auxiliarySubdivision_fits (H : SideLength) {K l d : ℝ} {n : ℕ}
    (hH : H.val = 24 * K) (hK : 1 ≤ K) (hl : 0 < l) (hl₁ : l ≤ 1)
    (hd' : d ≤ 2 * K) (hMul : l * (n : ℝ) = d) :
    let base : Fin 3 → ℝ := fun _ ↦ (H.val - d) / 2
    ∀ i ∈ localSubdivisionFinset n,
      localGridEnlargedCube (localGridOrigin base l i) l ⊆ localHalfOpenCube 0 H.val := by
  intro base i hi x hx j hj
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
  have hIndex₀ : 0 ≤ ((k j).val : ℝ) := Nat.cast_nonneg _
  have hIndex₁ : ((k j).val : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (k j).isLt.le
  have hUpper : l * ((k j).val : ℝ) ≤ d := (mul_le_mul_of_nonneg_left hIndex₁ hl.le).trans_eq hMul
  have hLower : 0 ≤ l * ((k j).val : ℝ) := mul_nonneg hl.le hIndex₀
  have hX := hx j hj
  change (H.val - d) / 2 + l * ((k j).val : ℝ) - 3 * l ≤ x j ∧
    x j ≤ (H.val - d) / 2 + l * ((k j).val : ℝ) + 3 * l at hX
  change 0 ≤ x j ∧ x j < 0 + H.val
  exact ⟨by linarith only [hX.1, hLower, hH, hd', hl₁, hK],
    by linarith only [hX.2, hUpper, hH, hd', hl₁, hK]⟩

/-- The local multiple-occupancy estimate for the physical input follows
from the actual auxiliary Fock output on the central plateau, its massive
reference defect, and the energy saved on the plateau. -/
theorem exists_exchangeCoarse_auxiliaryMultiple_le
    (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) {β₀ D : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) :
    ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧
      ∀ {I : Type*} (cells : Finset I) (H : SideLength) (v : Interaction)
      (auxiliary : I → FockSpectralTrial H v) {n : ℕ} {d l u K β E Nplus physicalMultiple : ℝ},
      H.val = 24 * K → 1 ≤ K → d ≤ 2 * K → l * (n : ℝ) = d →
      0 < l → l ≤ 1 → 0 < u → u ≤ u₀ → u ≤ l ^ 2 → u * R₀ ≤ l / 2 → β₀ ≤ β →
      u * K ^ 3 = K → 0 ≤ E → 0 ≤ Nplus → LocalTorusComparisonProfile v f u R₀ →
      (∀ i ∈ cells, Summable (auxiliary i).weightedSectorEnergy) →
      let base : Fin 3 → ℝ := fun _ ↦ (H.val - d) / 2
      let M (i : I) := (auxiliary i).localGridMultipleCountMean base l (localSubdivisionFinset n)
      let U (i : I) := (auxiliary i).localGridPairEnergyMean base l (localSubdivisionFinset n)
      let R (i : I) := (auxiliary i).massiveReferenceDefect β u
      physicalMultiple = ∑ i ∈ cells, M i →
      (∑ i ∈ cells, (U i + R i)) ≤ D * (E + (cells.card : ℝ) * K + u * Nplus) →
      (u / l ^ 3) * physicalMultiple ≤ C * (E + (cells.card : ℝ) * K / l + u * Nplus) := by
  obtain ⟨C, u₀, hC, hU₀, hLocal⟩ := exists_localExchange_fockMultiple_bound f hf hf₀ hM hSupp hPos hβ₀
  refine ⟨C * (D + 24 ^ 3), u₀, by positivity, hU₀, ?_⟩
  intro I cells H v auxiliary n d l u K β E Nplus physicalMultiple hH hK hd' hMul hl hl₁ hu hu₀ hul hRange
    hβ hScale hE hN hProfile hEnergy base multiple pair defect hPlateau hRough
  have hFits := exchangeCoarse_auxiliarySubdivision_fits H hH hK hl hl₁ hd' hMul
  have hVol : u * (∑ _i ∈ cells, H.val ^ 3) ≤ 24 ^ 3 * ((cells.card : ℝ) * K) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [hH, mul_pow, mul_left_comm (cells.card : ℝ), ← mul_assoc u, mul_comm u (24 ^ 3), mul_assoc,
      mul_left_comm u, hScale]
  rw [hPlateau]
  exact exchange_multiple_of_rough cells multiple pair defect (fun _ ↦ H.val ^ 3) hl hl₁
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hK)) hC.le hD (by norm_num)
    (add_nonneg hE (mul_nonneg hu.le hN)) hVol (fun i hi ↦ hLocal H base (localSubdivisionFinset n)
      (by linarith only [hH, hK]) hl hl₁ hu hu₀ hul hRange hβ hu hFits v hProfile (auxiliary i) (hEnergy i hi)
      ((auxiliary i).massiveReferenceDefect_nonneg (hβ₀.trans_le hβ) hu (hEnergy i hi))) hRough

/-- Equation `eq:coarse` on each actual periodic grid union, with the local
input expressed in terms of auxiliary Fock energies and the exact plateau
readout. The mesh and dilution thresholds are uniform in the torus and
the selected family of cells. -/
theorem exists_exchangeCoarseMesh_integral_localNumber_le_of_auxiliaryEnergy
    (f : ℝ → ℝ) (hf : Measurable f) (hf₀ : ∀ r, 0 ≤ f r)
    {M R₀ : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hSupp : ∀ r, R₀ < r → f r = 0)
    (hPos : 0 < ∫ x : Fin 3 → ℝ, f (positionDisplacementNorm x)) {β₀ D : ℝ} (hβ₀ : 0 < β₀) (hD : 0 ≤ D) :
    ∃ l₀ D' u₀ : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 ≤ D' ∧ 0 < u₀ ∧
    ∀ (L H : SideLength) {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
      (μ : Measure (ι → Torus L)) [IsProbabilityMeasure μ] (v : Interaction) {u K E β : ℝ},
      H.val = 24 * K → 0 < u → u ≤ u₀ → u ≤ (l₀ / 2) ^ 2 → u * R₀ ≤ l₀ / 4 → β₀ ≤ β →
      1 ≤ K → K ≤ torusMeshWidth L m → torusMeshWidth L m ≤ 2 * K → u * K ^ 3 = K → 0 ≤ E →
      LocalTorusComparisonProfile v f u R₀ →
      let d := torusMeshWidth L m
      let n := exchangeCoarseMeshSubdivision L m l₀
      let l := torusMeshWidth L (m * n)
      let base : Fin 3 → ℝ := fun _ ↦ (H.val - d) / 2
      (∀ (hn : 0 < n) (s : Finset (Child m)), s.Nonempty →
        ∃ auxiliary : Child m → FockSpectralTrial H v,
          (∀ i ∈ s, Summable (auxiliary i).weightedSectorEnergy) ∧
          (∑ i ∈ exchangeCoarseMeshRefinement hn s,
            ∫ X, (localMultipleCount (torusMeshCell L i) X : ℝ) ∂μ) =
              ∑ j ∈ s, (auxiliary j).localGridMultipleCountMean base l (localSubdivisionFinset n) ∧
          (∑ j ∈ s, ((auxiliary j).localGridPairEnergyMean base l (localSubdivisionFinset n) +
            (auxiliary j).massiveReferenceDefect β u)) ≤
            D * (E + (s.card : ℝ) * K + u * ∫ X,
              (localNumber (exchangeCoarseMeshEnlarged L s K) X : ℝ) ∂μ)) →
      ∀ s : Finset (Child m), (∫ X, (localNumber (exchangeCoarseMeshRegion L s) X : ℝ) ∂μ) ≤
        D' * ((s.card : ℝ) * d ^ 3 + E / u) := by
  obtain ⟨C, u₀, hC, hu₀, hMultiple⟩ := exists_exchangeCoarse_auxiliaryMultiple_le f hf hf₀ hM hSupp hPos hβ₀ hD
  obtain ⟨l₀, D', hl₀, hl₁, hD', hCoarse⟩ := exists_exchangeCoarseMesh_integral_localNumber_le hC.le
  refine ⟨l₀, D', u₀, hl₀, hl₁, hD', hu₀, ?_⟩
  intro L H m _ ι _ μ hProb v u K E β hH hu hu' hul hRad hβ hK hWidth hWidth' hScale hE hProfile
    d n l base hAux s
  obtain ⟨hn, hlo, hhi, hMul⟩ := exchangeCoarseMeshSubdivision_width L hl₀
    (hl₁.le.trans (hK.trans hWidth))
  have hl : 0 < l := (half_pos hl₀).trans_le hlo
  have hl₁' : l ≤ 1 := hhi.trans hl₁.le
  have hul' : u ≤ l ^ 2 := hul.trans (pow_le_pow_left₀ (half_pos hl₀).le hlo 2)
  have hRad' : u * R₀ ≤ l / 2 := hRad.trans (by linarith only [hlo])
  refine @hCoarse L m _ ι _ μ hProb u K E hu hK hWidth hWidth' hScale hE ?_ s
  intro hn' a ha
  obtain ⟨auxiliary, hEnergy, hPlateau, hRough⟩ := hAux hn' a ha
  exact hMultiple a H v auxiliary hH hK hWidth' hMul hl hl₁' hu hu' hul' hRad' hβ hScale hE
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _) hProfile hEnergy hPlateau hRough

end
end BoseEinstein
