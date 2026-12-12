import BoseEinstein.ExchangeFillingNativeManyChartUpperGradientBound
import BoseEinstein.ExchangeFillingManyChartIdealPositionLaw
import BoseEinstein.ExchangeFillingManyChartIdealGibbsOutput
import BoseEinstein.ExchangeFillingNativeManyChartKineticCharges

/-! The simultaneous screen charge in the actual independent massive ideal Gibbs mixture. -/

namespace BoseEinstein

open Filter MeasureTheory Set ExchangeFillingNativeChartFamily
open scoped Classical ENNReal BigOperators
noncomputable section

open private piWeight_splitAt from BoseEinstein.ExchangeFillingManyChartInputEntropy
open private isClosed_exchangeFillingNativeUpperScreenRegion from BoseEinstein.ExchangeFillingNativeScreenGradient
open private displacedOccupationBornLaw_single from BoseEinstein.ExchangeFillingManyChartIdealPositionLaw

local notation "Ideal" => ℕ × ExcitedOccupation

variable {b : Box} {v : Interaction} (s : SectorSpectralTrial b v)

/-- The physical canonical spectral column's position law with its particle count. -/
def manyChartPhysicalPurePositionLaw (i : s.Index) : Measure (CoherentPositionConfiguration (Torus b.side)) :=
  Measure.map (Sigma.mk b.particles) ((volume : Measure (Configuration b)).withDensity
    (fun x ↦ ENNReal.ofReal (‖(formEmbedding b v (s.state i)).val x‖ ^ 2)))

/-- The actual original physical canonical position law. -/
def manyChartPhysicalPositionLaw : Measure (CoherentPositionConfiguration (Torus b.side)) :=
  Measure.sum (fun i : s.Index ↦ ENNReal.ofReal (s.weight i) • manyChartPhysicalPurePositionLaw s i)

set_option backward.isDefEq.respectTransparency false in
private theorem isProbabilityMeasure_manyChartPhysicalPurePositionLaw (i : s.Index) :
    IsProbabilityMeasure (manyChartPhysicalPurePositionLaw s i) := by
  refine ⟨?_⟩
  rw [manyChartPhysicalPurePositionLaw, Measure.map_apply (measurable_coherentPosition_mk _)
    MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal ((Lp.memLp (formEmbedding b v (s.state i)).val).integrable_norm_pow
    (by decide : (2 : ℕ) ≠ 0)) (Eventually.of_forall (fun _ ↦ sq_nonneg _)), integral_lp_norm_sq]
  have h : ‖(formEmbedding b v (s.state i)).val‖ = 1 := s.orthonormal_state.norm_eq_one i
  norm_num [h]

theorem isProbabilityMeasure_manyChartPhysicalPositionLaw : IsProbabilityMeasure (manyChartPhysicalPositionLaw s) := by
  refine ⟨?_⟩
  rw [manyChartPhysicalPositionLaw, Measure.sum_apply _ MeasurableSet.univ]
  let (i : s.Index) : IsProbabilityMeasure (manyChartPhysicalPurePositionLaw s i) :=
    isProbabilityMeasure_manyChartPhysicalPurePositionLaw s i
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg s.weight_nonneg s.weight_sum.summable, s.weight_sum.tsum_eq, ENNReal.ofReal_one]

variable {C : Type*} [Fintype C] [DecidableEq C] {M : SideLength}

private theorem tsum_manyChartIdealInputWeight_pair (h : s.Index → Ideal → ℝ≥0∞) (c : C)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    (∑' j : ManyChartIdealInputLabel s C, ENNReal.ofReal (manyChartIdealInputWeight s M β u j) * h j.1 (j.2 c)) =
      ∑' i : s.Index, ∑' a : Ideal, ENNReal.ofReal (s.weight i) * ENNReal.ofReal (displacedThermalWeight M β u a) * h i a := by
  let D := {d : C // d ≠ c}
  let q (a : Ideal) := displacedThermalWeight M β u a
  let A (z : D → Ideal) := ∏ d, q (z d)
  have hA : HasSum A 1 := hasSum_exchangeFillingFiniteProductWeight (fun _ : D ↦ q)
    (fun _ _ ↦ (displacedThermalWeight_pos M β u _).le) (fun _ ↦ displacedThermalWeight_hasSum M hβ hu)
  have hAs : ∑' z, ENNReal.ofReal (A z) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Finset.prod_nonneg (fun _ _ ↦ (displacedThermalWeight_pos M β u _).le))
      hA.summable, hA.tsum_eq, ENNReal.ofReal_one]
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro i
  rw [← (Equiv.piSplitAt c (fun _ : C ↦ Ideal)).symm.tsum_eq, ENNReal.tsum_prod']
  apply tsum_congr
  intro a
  calc
    _ = ∑' z, (ENNReal.ofReal (s.weight i) * ENNReal.ofReal (q a) * h i a) * ENNReal.ofReal (A z) := by
      apply tsum_congr
      intro z
      have hC : (Equiv.piSplitAt c (fun _ : C ↦ Ideal)).symm (a, z) c = a := by simp
      change ENNReal.ofReal (s.weight i * ∏ d, q ((Equiv.piSplitAt c (fun _ : C ↦ Ideal)).symm (a, z) d)) *
        h i ((Equiv.piSplitAt c (fun _ : C ↦ Ideal)).symm (a, z) c) = _
      rw [piWeight_splitAt (fun _ : C ↦ q) c (a, z), hC,
        ENNReal.ofReal_mul (s.weight_nonneg i), ENNReal.ofReal_mul (displacedThermalWeight_pos M β u a).le]
      dsimp only [q, A]
      ac_rfl
    _ = _ := by rw [ENNReal.tsum_mul_left, hAs, mul_one]

set_option backward.isDefEq.respectTransparency false in
private theorem lintegral_manyChartPhysicalIdeal_pair (g : CoherentPositionConfiguration (Torus b.side) ×
      CoherentPositionConfiguration (Torus M) → ℝ≥0∞) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    (∫⁻ z, g z ∂((manyChartPhysicalPositionLaw s).prod (weylDisplacedThermalPosition M hβ hu 0))) =
      ∑' i : s.Index, ∑' a : Ideal, ENNReal.ofReal (s.weight i) * ENNReal.ofReal (displacedThermalWeight M β u a) *
        ∫⁻ z, g z ∂((manyChartPhysicalPurePositionLaw s i).prod (manyChartIdealOccupationPositionLaw M a)) := by
  let (i : s.Index) : IsProbabilityMeasure (manyChartPhysicalPurePositionLaw s i) :=
    isProbabilityMeasure_manyChartPhysicalPurePositionLaw s i
  let (a : Ideal) : IsProbabilityMeasure (manyChartIdealOccupationPositionLaw M a) := by
    constructor
    rw [← displacedOccupationBornLaw_single, displacedOccupationBornLaw_mass]
    simp
  let : IsProbabilityMeasure (Measure.sum (fun a : Ideal ↦ ENNReal.ofReal (displacedThermalWeight M β u a) •
      manyChartIdealOccupationPositionLaw M a)) := by
    rw [← weylDisplacedThermalPosition_zero_eq_idealOccupationPositionLaw M hβ hu]
    infer_instance
  rw [manyChartPhysicalPositionLaw, weylDisplacedThermalPosition_zero_eq_idealOccupationPositionLaw M hβ hu,
    Measure.prod_sum_left, lintegral_sum_measure]
  apply tsum_congr
  intro i
  rw [Measure.prod_sum_right, lintegral_sum_measure]
  apply tsum_congr
  intro a
  rw [Measure.prod_smul_left, Measure.prod_smul_right, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
omit [Fintype C] [DecidableEq C] in
private theorem lintegral_manyChartIdealInputJet_pair (w : BoundedRepulsion) (j : ManyChartIdealInputLabel s C)
    (c : C) (g : CoherentPositionConfiguration (Torus b.side) × CoherentPositionConfiguration (Torus M) → ℝ≥0∞)
    (hg : Measurable g) :
    let k := manyChartIdealInputNumberBySpecies (b := b) j.2
    let U := manyChartIdealInputJet s M w j
    (∫⁻ xy : Configuration (inputSpeciesBox b.side M k none) × Configuration (inputSpeciesBox b.side M k (some c)),
      g (⟨k none, xy.1⟩, ⟨k (some c), xy.2⟩)
      ∂((inputJetPositionLaw b.side M k none (U none)).prod (inputJetPositionLaw b.side M k (some c) (U (some c))))) =
      ∫⁻ z, g z ∂((manyChartPhysicalPurePositionLaw s j.1).prod (manyChartIdealOccupationPositionLaw M (j.2 c))) := by
  intro k U
  let P := inputJetPositionLaw b.side M k none (U none)
  let Q := inputJetPositionLaw b.side M k (some c) (U (some c))
  let : IsProbabilityMeasure P := isProbabilityMeasure_inputJetPositionLaw b.side M k none _
    (norm_manyChartIdealInputJet_wave s M w j none)
  let : IsProbabilityMeasure Q := isProbabilityMeasure_inputJetPositionLaw b.side M k (some c) _
    (norm_manyChartIdealInputJet_wave s M w j (some c))
  let fP : Configuration (inputSpeciesBox b.side M k none) → CoherentPositionConfiguration (Torus b.side) :=
    @Sigma.mk ℕ (fun n ↦ Fin n → Torus b.side) (k none)
  let fQ : Configuration (inputSpeciesBox b.side M k (some c)) → CoherentPositionConfiguration (Torus M) :=
    @Sigma.mk ℕ (fun n ↦ Fin n → Torus M) (k (some c))
  have hfP : Measurable fP := measurable_coherentPosition_mk _
  have hfQ : Measurable fQ := measurable_coherentPosition_mk _
  have hP : P.map fP = manyChartPhysicalPurePositionLaw s j.1 := rfl
  have hMass : (U (some c)).1 = ((occupationBasis ⟨idealExchangeInputNumber (j.2 c), M⟩)
      (grandOccupationZeroModeEquiv.symm (j.2 c)).2).val := by
    change (formEmbedding ⟨idealExchangeInputNumber (j.2 c), M⟩ (.bounded w)
      (manyChartIdealInputForm M w (j.2 c))).val = _
    rw [manyChartIdealInputForm_wave]
  have hQ : Q.map fQ = manyChartIdealOccupationPositionLaw M (j.2 c) := by
    change Measure.map _ ((volume : Measure (Configuration (inputSpeciesBox b.side M k (some c)))).withDensity
      (fun x ↦ ENNReal.ofReal (‖(U (some c)).1 x‖ ^ 2))) = _
    rw [hMass]
    rfl
  change (∫⁻ xy, g (Prod.map fP fQ xy) ∂(P.prod Q)) = _
  rw [← hP, ← hQ, Measure.map_prod_map P Q hfP hfQ]
  exact (lintegral_map hg (hfP.prodMap hfQ)).symm

variable [MeasurableSpace C] [MeasurableSingletonClass C]

/-- The exact full screening-gradient expectation on one occupied pure input label. -/
def manyChartIdealUpperScreenCharge (F : ExchangeFillingNativeChartFamily C b.side M) (K r : ℝ)
    (w : BoundedRepulsion) (hb : 0 < b.particles) (j : ManyChartIdealInputLabel s C) : ℝ≥0∞ :=
  let k := manyChartIdealInputNumberBySpecies (b := b) j.2
  let E := manyChartIdealInputLabels hb j.2
  let U := manyChartIdealInputJet s M w j
  ∫⁻ x, ENNReal.ofReal (manyChartScreenGradient (F.upperScreenAngle K r) x) *
    ENNReal.ofReal (‖(symmetricProductJetAt b.side M k E U).1 x‖ ^ 2)
    ∂(Measure.pi (fun _ : Fin (manyChartIdealInputLastLabel (b := b) j.2 + 1) ↦ inputVolume C b.side M))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1750000 in
/-- On the actual many-chart massive ideal Gibbs curve, both types of screening
cost at most a universal constant times the radius and the original chart populations. -/
theorem exists_tsum_manyChartIdealUpperScreenCharge_le :
    ∃ D > (0 : ℝ), ∀ (F : ExchangeFillingNativeChartFamily C b.side M) (w : BoundedRepulsion)
      (hb : 0 < b.particles) {β u K r : ℝ}, 0 < β → 0 < u → 0 < K → F.IsCanonicalUpper K →
      0 < r → 6 * r < b.side.val → 6 * r < M.val → 3 * r ≤ K / 16 →
      let ρ := massiveIdealBoxDensity M β u
      (∑' j : ManyChartIdealInputLabel s C, ENNReal.ofReal (manyChartIdealInputWeight s M β u j) *
        manyChartIdealUpperScreenCharge s F K r w hb j) ≤
        ENNReal.ofReal (D * r) * ∑ c, (ENNReal.ofReal ρ *
          (∫⁻ X, localExchangePositionCount (exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K) X
            ∂manyChartPhysicalPositionLaw s) +
          ENNReal.ofReal (2 * ρ ^ 2) * volume (exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) K)) := by
  obtain ⟨D, hD, hDPoint⟩ := exists_upperFullGradient_le_upperScreenCollision (C := C)
  refine ⟨108 * Real.pi * D, by positivity, fun F w hb {β u K r} hβ hu hK hF hr hrL hrM hSmall ↦ ?_⟩
  intro ρ
  let P := manyChartPhysicalPositionLaw s
  let Q := weylDisplacedThermalPosition M hβ hu 0
  let : IsProbabilityMeasure P := isProbabilityMeasure_manyChartPhysicalPositionLaw s
  let g (c : C) := F.upperScreenCollision K r c
  have hL (c : C) : 5 * K ≤ b.side.val := hF.1 c ▸ F.physicalFits c
  have hM (c : C) : 5 * K ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  have hg (c : C) : Measurable (g c) := F.measurable_upperScreenCollision hK c (hL c) (hM c)
  let H (c : C) (i : s.Index) (a : Ideal) :=
    ∫⁻ z, g c z ∂((manyChartPhysicalPurePositionLaw s i).prod (manyChartIdealOccupationPositionLaw M a))
  let W (j : ManyChartIdealInputLabel s C) := ENNReal.ofReal (manyChartIdealInputWeight s M β u j)
  let A (j : ManyChartIdealInputLabel s C) := manyChartIdealUpperScreenCharge s F K r w hb j
  let S := ENNReal.ofReal (D / r ^ 2)
  have hPure (j : ManyChartIdealInputLabel s C) : A j ≤ ∑ c, S * H c j.1 (j.2 c) := by
    let k := manyChartIdealInputNumberBySpecies (b := b) j.2
    let E := manyChartIdealInputLabels hb j.2
    let U := manyChartIdealInputJet s M w j
    exact (F.lintegral_upperScreenGradient_le_collisions_of_pointwise k D
      (fun c ↦ hDPoint b.side M F c hK (hL c) (hM c) hr hrL hrM hSmall) E U
      (manyChartIdealInputJet_isBosonic s M w j) (norm_manyChartIdealInputJet_wave s M w j) hK hF hr hrL hrM).trans_eq
        (Finset.sum_congr rfl (fun c _ ↦ congrArg (S * ·) (lintegral_manyChartIdealInputJet_pair s w j c (g c) (hg c))))
  have hMean (c : C) :
      (∑' j : ManyChartIdealInputLabel s C, W j * H c j.1 (j.2 c)) = ∫⁻ z, g c z ∂(P.prod Q) := by
    rw [tsum_manyChartIdealInputWeight_pair s (H c) c hβ hu]
    exact (lintegral_manyChartPhysicalIdeal_pair s (g c) hβ hu).symm
  calc
    _ ≤ ∑' j : ManyChartIdealInputLabel s C, W j * ∑ c, S * H c j.1 (j.2 c) :=
      ENNReal.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left (hPure j) zero_le)
    _ = ∑ c, S * ∫⁻ z, g c z ∂(P.prod Q) := by
      simp only [Finset.mul_sum]
      rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
      apply Finset.sum_congr rfl
      intro c _
      simp_rw [show ∀ j : ManyChartIdealInputLabel s C, W j * (S * H c j.1 (j.2 c)) =
        S * (W j * H c j.1 (j.2 c)) from fun j ↦ by ac_rfl]
      rw [ENNReal.tsum_mul_left, hMean c]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c _
      let Wc := exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K
      let Vc := exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) K
      have hW := (isClosed_exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) (hL c) hK).measurableSet
      have hV := (isClosed_exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) (hM c) hK).measurableSet
      have hCollision := lintegral_localExchangeIdealScreenCollision_le M P hβ hu hW hV
        (measurable_localExchangeTransport b.side M (F.physicalOrigin c) (F.auxiliaryOrigin c))
        (show 0 ≤ 3 * r by positivity)
      calc
        _ ≤ S * (ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3) * (ENNReal.ofReal ρ *
            (∫⁻ X, localExchangePositionCount Wc X ∂P) + ENNReal.ofReal (2 * ρ ^ 2) * volume Vc)) :=
          mul_le_mul_of_nonneg_left hCollision zero_le
        _ = _ := by
          have hFactor : D / r ^ 2 * (4 * Real.pi * (3 * r) ^ 3) = (108 * Real.pi * D) * r := by
            field_simp
            ring
          dsimp only [S, Wc, Vc, P]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hFactor]

/-- The whole exact upper kinetic increment on a normalized Gibbs input label. -/
def manyChartIdealUpperKineticCharge (F : ExchangeFillingNativeChartFamily C b.side M) (K r : ℝ)
    (w : BoundedRepulsion) (hb : 0 < b.particles) (j : ManyChartIdealInputLabel s C) : ℝ≥0∞ :=
  let k := manyChartIdealInputNumberBySpecies (b := b) j.2
  let E := manyChartIdealInputLabels hb j.2
  let U := manyChartIdealInputJet s M w j
  ∑ q : Fin (manyChartIdealInputLastLabel (b := b) j.2 + 1) × Fin 3, ∫⁻ x,
    F.kineticWeight (F.upperScreenAngle K r) q x * ENNReal.ofReal (‖(symmetricProductJetAt b.side M k E U).1 x‖ ^ 2)
    ∂(Measure.pi (fun _ : Fin (manyChartIdealInputLastLabel (b := b) j.2 + 1) ↦ inputVolume C b.side M))

/-- The quantitative upper bound is on the actual added real kinetic form. -/
theorem manyChartIdealUpperKineticCharge_eq_ofReal (F : ExchangeFillingNativeChartFamily C b.side M)
    {K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K) (hr : 0 < r)
    (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val) (w : BoundedRepulsion)
    (hb : 0 < b.particles) (j : ManyChartIdealInputLabel s C) :
    let N := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let k := manyChartIdealInputNumberBySpecies (b := b) j.2
    let U := (symmetricProductJetAt b.side M k (manyChartIdealInputLabels hb j.2) (manyChartIdealInputJet s M w j)).1
    manyChartIdealUpperKineticCharge s F K r w hb j =
      ENNReal.ofReal (∑ q : Fin N × Fin 3, ∫ x, (F.kineticWeight (F.upperScreenAngle K r) q x).toReal * ‖U x‖ ^ 2
        ∂(Measure.pi (fun _ : Fin N ↦ inputVolume C b.side M))) := by
  let m := manyChartIdealInputLastLabel (b := b) j.2
  let k := manyChartIdealInputNumberBySpecies (b := b) j.2
  let U := (symmetricProductJetAt b.side M k (manyChartIdealInputLabels hb j.2) (manyChartIdealInputJet s M w j)).1
  obtain ⟨B, hB, hBound⟩ := F.exists_kineticWeight_upperScreenAngle_bound (m := m) hK hF hr hrL hrM
  exact (F.ofReal_sum_integral_kineticWeight_eq (F.upperScreenAngle K r) (F.measurable_upperScreenAngle K r)
    (fun a i j ↦ F.inputDirectionallyDifferentiable_upperScreenAngle hK hF hr hrL hrM i a j) B hB hBound U).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1150000 in
/-- On the actual simultaneous upper Gibbs input, the full kinetic excess is the
sum of the bounded short-range screen cost and an inverse-square rotation cost. -/
theorem exists_tsum_manyChartIdealUpperKineticCharge_le (F : ExchangeFillingNativeChartFamily C b.side M) :
    ∃ D > (0 : ℝ), ∃ A > (0 : ℝ), ∀ (w : BoundedRepulsion) (hb : 0 < b.particles) {β u K r : ℝ},
      0 < β → 0 < u → 0 < K → F.IsCanonicalUpper K → 0 < r → 6 * r < b.side.val → 6 * r < M.val → 3 * r ≤ K / 16 →
      let ρ := massiveIdealBoxDensity M β u
      let P := manyChartPhysicalPositionLaw s
      (∑' j : ManyChartIdealInputLabel s C, ENNReal.ofReal (manyChartIdealInputWeight s M β u j) *
        manyChartIdealUpperKineticCharge s F K r w hb j) ≤
        ENNReal.ofReal (D * r) * (∑ c, (ENNReal.ofReal ρ *
          (∫⁻ X, localExchangePositionCount (exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K) X ∂P) +
          ENNReal.ofReal (2 * ρ ^ 2) * volume (exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) K))) +
        ENNReal.ofReal ((A / K) ^ 2) * (3 * ∑' j : ManyChartIdealInputLabel s C,
          ENNReal.ofReal (manyChartIdealInputWeight s M β u j) * (manyChartIdealInputTotalNumber (b := b) j.2 : ℝ≥0∞)) := by
  obtain ⟨D, hD, hScreen⟩ := exists_tsum_manyChartIdealUpperScreenCharge_le (C := C) (M := M) s
  obtain ⟨A, hA, hRotation⟩ := F.exists_sum_lintegral_upperKineticWeight_le_screenGradient_add_count
  refine ⟨D, hD, A, hA, fun w hb {β u K r} hβ hu hK hF hr hrL hrM hSmall ↦ ?_⟩
  intro ρ P
  let W (j : ManyChartIdealInputLabel s C) := ENNReal.ofReal (manyChartIdealInputWeight s M β u j)
  let N (j : ManyChartIdealInputLabel s C) := (manyChartIdealInputTotalNumber (b := b) j.2 : ℝ≥0∞)
  let S (j : ManyChartIdealInputLabel s C) := manyChartIdealUpperScreenCharge s F K r w hb j
  let T (j : ManyChartIdealInputLabel s C) := manyChartIdealUpperKineticCharge s F K r w hb j
  let B := ENNReal.ofReal ((A / K) ^ 2)
  have hPure (j : ManyChartIdealInputLabel s C) : T j ≤ S j + B * (3 * N j) := by
    let k := manyChartIdealInputNumberBySpecies (b := b) j.2
    let E := manyChartIdealInputLabels hb j.2
    let u := manyChartIdealInputJet s M w j
    let U := (symmetricProductJetAt b.side M k E u).1
    have hNorm : ‖U‖ = 1 := by
      rw [norm_symmetricProductJetAt_wave b.side M k E u (manyChartIdealInputJet_isBosonic s M w j)]
      change (∏ t, ‖(manyChartIdealInputJet s M w j t).1‖) = 1
      simp only [norm_manyChartIdealInputJet_wave, Finset.prod_const_one]
    have h := hRotation hK hF hr hrL hrM U hNorm
    have hN : ((manyChartIdealInputLastLabel (b := b) j.2 + 1 : ℕ) : ℝ≥0∞) = N j :=
      congrArg (fun n : ℕ ↦ (n : ℝ≥0∞)) (manyChartIdealInputLastLabel_add_one hb j.2)
    rw [hN] at h
    exact h
  calc
    _ ≤ ∑' j : ManyChartIdealInputLabel s C, W j * (S j + B * (3 * N j)) :=
      ENNReal.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left (hPure j) zero_le)
    _ = (∑' j : ManyChartIdealInputLabel s C, W j * S j) + B * (3 * ∑' j, W j * N j) := by
      simp only [mul_add, ENNReal.tsum_add]
      congr 1
      simp_rw [show ∀ j : ManyChartIdealInputLabel s C, W j * (B * (3 * N j)) = B * (3 * (W j * N j)) from fun _ ↦ by ac_rfl,
        ENNReal.tsum_mul_left]
    _ ≤ _ := add_le_add (hScreen F w hb hβ hu hK hF hr hrL hrM hSmall) le_rfl

end
end BoseEinstein
