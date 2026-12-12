import BoseEinstein.ExchangeFillingManyChartLowerFockMean

/-! A summed surface bound for the actual lower auxiliary number error. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private lintegral_fockPositionCount_lt_top from BoseEinstein.ExchangeFillingManyChartLowerFockMean

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem sum_localExchangePositionCount_lowerPhysicalShell_le_collar {K : ℝ}
    (hF : F.IsCanonicalLower M.val K) (z : CoherentPositionConfiguration (Torus L)) :
    (∑ c, localExchangePositionCount (F.lowerPhysicalShellRegion M.val K c) z) ≤
      localExchangePositionCount (exchangeFillingCollarRegion (Finset.univ : Finset C) L F.physicalOrigin M.val 0 (3 * K)) z := by
  let Q (c : C) := F.lowerPhysicalShellRegion M.val K c
  let R := exchangeFillingCollarRegion (Finset.univ : Finset C) L F.physicalOrigin M.val 0 (3 * K)
  have hQR (c : C) : Q c ⊆ R := fun x hx ↦ mem_iUnion₂.mpr
    ⟨c, Finset.mem_univ c, F.lowerPhysicalShellRegion_subset_collar M.val K c hx⟩
  change (∑ c, ∑ i : Fin z.1, (Q c).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z.2 i)) ≤
    ∑ i : Fin z.1, R.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z.2 i)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : ∃ c, z.2 i ∈ Q c
  · obtain ⟨c, hc⟩ := h
    rw [Finset.sum_eq_single c, indicator_of_mem hc, indicator_of_mem (hQR c hc)]
    · intro d _ hd
      have hD : z.2 i ∉ Q d := by
        intro hx
        have hD := F.physicalDisjoint hd
        change Disjoint (localExchangeCell L (F.physicalOrigin d) (F.H d))
          (localExchangeCell L (F.physicalOrigin c) (F.H c)) at hD
        rw [hF.1 d, hF.1 c] at hD
        exact Set.disjoint_left.mp hD hx.1 hc.1
      exact indicator_of_notMem hD _
    · simp
  · have hZero (c : C) : (Q c).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z.2 i) = 0 :=
      indicator_of_notMem (fun hc ↦ h ⟨c, hc⟩) _
    simp only [hZero, Finset.sum_const_zero, zero_le]

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
set_option maxHeartbeats 1200000 in
/-- A single coarse input count allowance bounds the original physical part
of all lower number errors. -/
theorem sum_lowerPhysicalShellMean_le_of_coarse {v : Interaction} (s : FockSpectralTrial L v)
    (base : Fin 3 → ℝ) {K D E μ : ℝ} (hK : 0 < K) (hKM : K ≤ M.val) (hKL : K ≤ L.val)
    (hF : F.IsCanonicalLower M.val K) (hD : 0 ≤ D)
    (hCoarse : ∀ G : Finset (Fin 3 → ℤ),
      (∫⁻ z, localExchangePositionCount (⋃ k ∈ G,
        localExchangeCell L (localTorusPositionProject L (localGridOrigin base K k)) K) z ∂s.exchangePositionMeasure).toReal ≤
        D * ((G.card : ℝ) * K ^ 3 + E / μ)) :
    (∑ c, (∫⁻ z, localExchangePositionCount (F.lowerPhysicalShellRegion M.val K c) z ∂s.exchangePositionMeasure).toReal) ≤
      378 * D * ((Fintype.card C : ℝ) * M.val ^ 2 * K) + D * (E / μ) := by
  let R (c : C) := F.lowerPhysicalShellRegion M.val K c
  let Q := exchangeFillingCollarRegion (Finset.univ : Finset C) L F.physicalOrigin M.val 0 (3 * K)
  let P (c : C) := ∫⁻ z, localExchangePositionCount (R c) z ∂s.exchangePositionMeasure
  have hR (c : C) : MeasurableSet (R c) := F.measurableSet_lowerPhysicalShellRegion M.val K c
  have hP (c : C) : P c ≠ ⊤ := (lintegral_fockPositionCount_lt_top s (R c) (hR c)).ne
  obtain ⟨G, hCard, hCover⟩ := exists_canonicalExchangeCollarTorusGridCover (Finset.univ : Finset C) L base F.physicalOrigin hK hKM
  let W := ⋃ k ∈ G, localExchangeCell L (localTorusPositionProject L (localGridOrigin base K k)) K
  have hW : MeasurableSet W := MeasurableSet.biUnion G.countable_toSet fun _ _ ↦ measurableSet_localExchangeCell _ _ _
  have hSub : Q ⊆ W := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
    obtain ⟨k, hk, hxk⟩ := hCover c hc (show (0 : ℝ) ≤ 0 from le_rfl) (by linarith : 3 * K ≤ 5 * K) x hxc
    rw [localTorusPositionProject_image_halfOpenCube _ _ hKL] at hxk
    exact mem_iUnion₂.mpr ⟨k, hk, hxk⟩
  have hMono (z : CoherentPositionConfiguration (Torus L)) : localExchangePositionCount Q z ≤ localExchangePositionCount W z :=
    Finset.sum_le_sum (fun i _ ↦ by
      by_cases h : z.2 i ∈ Q
      · rw [indicator_of_mem h, indicator_of_mem (hSub h)]
      · rw [indicator_of_notMem h]; exact zero_le)
  have hLe : (∑ c, P c) ≤ ∫⁻ z, localExchangePositionCount W z ∂s.exchangePositionMeasure := by
    unfold P
    rw [← lintegral_finsetSum _ (fun c _ ↦ measurable_localExchangePositionCount (hR c))]
    exact lintegral_mono (fun z ↦ (F.sum_localExchangePositionCount_lowerPhysicalShell_le_collar hF z).trans (hMono z))
  have hVolume : (G.card : ℝ) * K ^ 3 ≤ 378 * ((Fintype.card C : ℝ) * M.val ^ 2 * K) := by
    have h := mul_le_mul_of_nonneg_right hCard (pow_nonneg hK.le 3)
    simp only [Finset.card_univ] at h
    refine h.trans_eq ?_
    field_simp [hK.ne']
  calc
    _ = (∑ c, P c).toReal := (ENNReal.toReal_sum (fun c _ ↦ hP c)).symm
    _ ≤ (∫⁻ z, localExchangePositionCount W z ∂s.exchangePositionMeasure).toReal :=
      ENNReal.toReal_mono (lintegral_fockPositionCount_lt_top s W hW).ne hLe
    _ ≤ D * ((G.card : ℝ) * K ^ 3 + E / μ) := hCoarse G
    _ ≤ D * (378 * ((Fintype.card C : ℝ) * M.val ^ 2 * K) + E / μ) :=
      mul_le_mul_of_nonneg_left (add_le_add hVolume le_rfl) hD
    _ = _ := by ring

variable (v : Option C → Interaction) (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

set_option maxHeartbeats 1300000 in
/-- The total lower live-arm auxiliary-number error is a surface term plus
one physical excess allowance for the entire disjoint family. -/
theorem sum_nativeGibbsLowerLiveMeanParticles_gap_le_of_coarse
    (base : Fin 3 → ℝ) {K A D E μ : ℝ} (hK : 0 < K) (hKM : K ≤ M.val) (hKL : K ≤ L.val)
    (hF : F.IsCanonicalLower M.val K) (hD : 0 ≤ D) (hA : 0 ≤ A) (r : ℝ)
    (hStat : ∀ c : C, (input (some c)).translationInvariantSpatialMeans)
    (hDensity : ∀ c : C, (input (some c)).meanParticles / M.val ^ 3 ≤ A)
    (w : C → Interaction) (out : ∀ c, FockSpectralTrial M (w c))
    (hNumber : ∀ c n, (out c).numberWeight n = ∑' z :
        ExchangeMixedArmFiber (nativeGibbsTotalCount L M v input) (some (c, false)) n,
      (∏ s, (input s).fullSpectralWeight (z.val.1 s)) *
        ‖F.nativeGibbsLowerOccupationsAtLabel v input M.val K r z.val.1 z.val.2‖ ^ 2)
    (hCoarse : ∀ G : Finset (Fin 3 → ℤ),
      (∫⁻ z, localExchangePositionCount (⋃ k ∈ G,
        localExchangeCell L (localTorusPositionProject L (localGridOrigin base K k)) K) z
        ∂(input none).exchangePositionMeasure).toReal ≤ D * ((G.card : ℝ) * K ^ 3 + E / μ)) :
    (∑ c, |(out c).meanParticles - (∫⁻ z, localExchangePositionCount (localExchangeCell L (F.physicalOrigin c) M.val) z
      ∂(input none).exchangePositionMeasure).toReal|) ≤
      378 * (D + A) * ((Fintype.card C : ℝ) * M.val ^ 2 * K) + D * (E / μ) := by
  let J (c : C) := (∫⁻ z, localExchangePositionCount (F.lowerPhysicalShellRegion M.val K c) z
    ∂(input none).exchangePositionMeasure).toReal
  let B := 378 * A * M.val ^ 2 * K
  have hPhysical : (∑ c, J c) ≤ 378 * D * ((Fintype.card C : ℝ) * M.val ^ 2 * K) + D * (E / μ) :=
    F.sum_lowerPhysicalShellMean_le_of_coarse (input none) base hK hKM hKL hF hD hCoarse
  calc
    _ ≤ ∑ c, (J c + B) := Finset.sum_le_sum fun c _ ↦
      F.meanParticles_gap_le_nativeGibbsLowerPhysicalShell_add_surface v input hK hKM hF r c
        (hStat c) hA (hDensity c) (out c) (hNumber c)
    _ = (∑ c, J c) + (Fintype.card C : ℝ) * B := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (378 * D * ((Fintype.card C : ℝ) * M.val ^ 2 * K) + D * (E / μ)) + (Fintype.card C : ℝ) * B :=
      add_le_add hPhysical le_rfl
    _ = _ := by dsimp only [B]; ring

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
