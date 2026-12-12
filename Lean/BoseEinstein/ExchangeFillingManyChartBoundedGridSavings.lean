import BoseEinstein.ExchangeFillingManyChartBoundedPlateauLaw

/-! The actual grid interaction of the live arms is paid by the original saved pairs. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private boundedTorusPairWeight measurable_boundedTorusPairWeight
  from BoseEinstein.ExchangeFillingNativeManyChartInteractions
open private measurable_plateauPairWeight from BoseEinstein.ExchangeFillingManyChartIdealBoundedPairBudget
open private physicalStayPairWeight_add_plateau_le from BoseEinstein.ExchangeFillingNativeManyChartUpperSavings
open private occupationSpeciesPair from BoseEinstein.ExchangeFillingNativeManyChartOccupationPairs

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M : SideLength} (F : ExchangeFillingNativeChartFamily C b.side M)

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume b.side M (C := C)
local notation "Occ" n => ExchangeOccupations S (Fintype.card (Fin n))

local instance boundedGridSavingsOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) :=
  Fintype.ofFinite _

omit [DecidableEq C] [MeasurableSingletonClass C] in
/-- The actual live-arm grid pair test on the normalized native occupation blocks. -/
def occupationAuxiliaryGridPairExpectation {N : ℕ}
    (W : ExchangeOccupationHilbertSum (I := Fin N) μ) (c : C) (v : BoundedRepulsion)
    (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ)) : ℝ :=
  ∑ k : Occ N, ∫ x : ExchangeSectorPositions (outputTorus b.side M) k.val,
    localTorusGridPairEnergy ⟨k.val (some (c, false)), M⟩ base l cells (.bounded v) (x (some (c, false))) *
      ‖(W k).val x‖ ^ 2 ∂exchangeSectorMeasure μ k.val

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- Each normalized joint Gibbs eigenlabel pays its actual bounded auxiliary
fine-grid pair energies out of the original physical pair saving. -/
theorem manyChartIdealUpper_boundedGridPair_le_plateau {K r d l : ℝ} {n : ℕ}
    (hK : 0 < K) (hL : 5 * K ≤ b.side.val) (hM : 5 * K ≤ M.val) (hF : F.IsCanonicalUpper K)
    (hOrig : ∀ c, F.auxiliaryOrigin c = exchangeUpperAuxiliaryChartCorner M K)
    (hl : 0 < l) (hd : d ≤ 2 * K) (hn : l * (n : ℝ) = d)
    (v : BoundedRepulsion) (hRange : v.range < 3 * K / 2)
    (s : SectorSpectralTrial b (.bounded v)) (w : BoundedRepulsion) (hb : 0 < b.particles)
    (j : ManyChartIdealInputLabel s C) :
    let W := manyChartIdealUpperOutput F K r s w hb j
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - d) / 2
    (∑ c : C, occupationAuxiliaryGridPairExpectation W c v base l (localSubdivisionFinset n)) ≤
      manyChartBoundedPlateauPair v b (F.upperPhysicalPlateau K) (formEmbedding b (.bounded v) (s.state j.1)).val := by
  intro W base
  let N := manyChartIdealInputLastLabel (b := b) j.2 + 1
  let q := manyChartIdealInputNumberBySpecies (b := b) j.2
  let E := manyChartIdealInputLabels hb j.2
  let V := manyChartIdealInputJet s M w j
  let u := (symmetricProductJetAt b.side M q E V).1
  let U := symmetricProductInputRepresentative b.side M q E V
  let θ := F.upperScreenAngle K r (ι := Fin N)
  let hθ := F.measurable_upperScreenAngle K r (ι := Fin N)
  let hz := F.upperScreenAngle_physical_zero K r (m := manyChartIdealInputLastLabel (b := b) j.2)
  let hU := measurable_symmetricProductInputRepresentative b.side M q E V
  let hRep := symmetricProductInputRepresentative_ae b.side M q E V
  let P := F.upperPhysicalPlateau K
  let vL := boundedTorusPairWeight v b.side
  let vP := plateauPairWeight P vL
  let vM := upperPlateauPairWeight v M (exchangeUpperAuxiliaryChartCorner M K) K
  obtain ⟨DL, hDL, hDL'⟩ := v.periodize_bounded b.side
  obtain ⟨DM, hDM, hDM'⟩ := v.periodize_bounded M
  have hVPL (x y : Torus b.side) : (vP x y).toReal ≤ DL := by
    have h₁ : vP x y ≤ vL x y := le_trans le_add_self
      (physicalStayPairWeight_add_plateau_le F hK hF vL P (fun _ _ h ↦ h) x y)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁).trans
      ((ENNReal.toReal_ofReal (v.periodize_nonneg _ _)).le.trans (hDL' _))
  have hVPM (x y : Torus M) : (vM x y).toReal ≤ DM :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (upperPlateauPairWeight_le_periodize _ _ _ _ _ _)).trans
      ((ENNReal.toReal_ofReal (v.periodize_nonneg _ _)).le.trans (hDM' _))
  have hV₁ := F.integral_jointOccupations_orderedLivePairEnergy θ hθ hz (F.upperScreenAngle_relabel K r)
    u U hU hRep (symmetricProductInputRepresentative_symmetric b.side M q E V)
    (fun _ _ ↦ 0) vM measurable_const (measurable_upperPlateauPairWeight _ _ _ _) hDM
    (fun _ _ ↦ by simpa only [ENNReal.toReal_zero] using hDM) hVPM
  have hV₂ := F.integral_canonicalUpper_joint_boundedPlateau hK hL hM hF hOrig v hRange θ hθ hz u U hU hRep
  have hV₃ := integral_symmetricProductInput_orderedPhysicalPair q E V (manyChartIdealInputJet_isBosonic s M w j)
    vP (measurable_plateauPairWeight P (F.measurableSet_upperPhysicalPlateau K) vL (measurable_boundedTorusPairWeight v b.side)) hDL hVPL
  have hNorm : (∏ c : C, ‖(V (some c)).1‖ ^ 2) = 1 := Finset.prod_eq_one (fun c _ ↦
    by rw [norm_manyChartIdealInputJet_wave s M w j (some c), one_pow])
  rw [hNorm, mul_one] at hV₃
  have hBoth : (∑ k : Occ N, ∫ x, occupationOrderedLivePairEnergy (fun _ _ : Torus b.side ↦ 0) vM k x *
      ‖(W k).val x‖ ^ 2 ∂exchangeSectorMeasure μ k.val) =
        2 * manyChartBoundedPlateauPair v b P (formEmbedding b (.bounded v) (s.state j.1)).val := by
    unfold manyChartBoundedPlateauPair
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    exact hV₁.trans (hV₂.trans hV₃)
  have hSplit (k : Occ N) (x : ExchangeSectorPositions (outputTorus b.side M) k.val) :
      occupationOrderedLivePairEnergy (fun _ _ : Torus b.side ↦ 0) vM k x =
        ∑ c : C, exchangeFillingOrderedPairs (fun y z ↦ (vM y z).toReal) (x (some (c, false))) := by
    have hZero {l : ℕ} {Y : Type} (x : Fin l → Y) : exchangeFillingOrderedPairs (fun _ _ ↦ (0 : ℝ)) x = 0 := by
      simp [exchangeFillingOrderedPairs]
    rw [occupationOrderedLivePairEnergy, Fintype.sum_option, Fintype.sum_prod_type]
    have hNone : exchangeFillingOrderedPairs (occupationSpeciesPair (fun _ _ ↦ 0) vM none) (x none) = 0 := by
      change exchangeFillingOrderedPairs (fun _ _ ↦ (0 : ℝ≥0∞).toReal) (x none) = 0
      exact hZero (x none)
    rw [hNone, zero_add]
    apply Finset.sum_congr rfl
    intro c _
    rw [Fintype.sum_bool]
    have hz := hZero (x (some (c, true)))
    exact (congrArg (fun z : ℝ ↦ z + exchangeFillingOrderedPairs
      (occupationSpeciesPair (fun _ _ ↦ 0) vM (some (c, false))) (x (some (c, false)))) hz).trans (zero_add _)
  have hPoint (k : Occ N) (x : ExchangeSectorPositions (outputTorus b.side M) k.val) :
      2 * (∑ c : C, localTorusGridPairEnergy ⟨k.val (some (c, false)), M⟩ base l (localSubdivisionFinset n)
        (.bounded v) (x (some (c, false)))) ≤ occupationOrderedLivePairEnergy (fun _ _ : Torus b.side ↦ 0) vM k x := by
    rw [hSplit, Finset.mul_sum]
    exact Finset.sum_le_sum (fun c _ ↦ two_localTorusGridPairEnergy_le_orderedPlateau v M hK hM hl hd hn (x (some (c, false))))
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
  rw [← hBoth]
  simp only [occupationAuxiliaryGridPairExpectation]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  let G (c : C) (x : ExchangeSectorPositions (outputTorus b.side M) k.val) := localTorusGridPairEnergy
    ⟨k.val (some (c, false)), M⟩ base l (localSubdivisionFinset n) (.bounded v) (x (some (c, false)))
  let X := ExchangeSectorPositions (outputTorus b.side M) k.val
  have hEval (c : C) : Measurable (fun x : X ↦ x (some (c, false))) := measurable_pi_apply _
  have hInt (c : C) : Integrable (fun x ↦ G c x * ‖(W k).val x‖ ^ 2) (exchangeSectorMeasure μ k.val) := by
    obtain ⟨D, _, hD⟩ := (Interaction.bounded v).pairEnergy_bounded ⟨k.val (some (c, false)), M⟩
    exact integrable_weighted_norm_sq (G c) ((measurable_localTorusGridPairEnergy _ _ _ _ _).comp (hEval c))
      (fun x ↦ localTorusGridPairEnergy_nonneg _ _ _ _ _ _) (fun x ↦
        (localTorusGridPairEnergy_le_pairEnergy _ _ _ _ _ _).trans (hD _)) (W k).val
  have hAll : Integrable (fun x ↦ occupationOrderedLivePairEnergy (fun _ _ : Torus b.side ↦ 0) vM k x * ‖(W k).val x‖ ^ 2)
      (exchangeSectorMeasure μ k.val) := by
    have hMeas := measurable_upperPlateauPairWeight v M (exchangeUpperAuxiliaryChartCorner M K) K
    simp_rw [hSplit k]
    simp_rw [Finset.sum_mul]
    apply integrable_finsetSum
    intro c _
    unfold exchangeFillingOrderedPairs
    simp_rw [Finset.sum_mul]
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    by_cases hij : i = j
    · simp [hij]
    simp only [hij, ite_false]
    have hLabel (i : Fin (k.val (some (c, false)))) : Measurable (fun x : X ↦ x (some (c, false)) i) :=
      (measurable_pi_apply i).comp (hEval c)
    exact integrable_weighted_norm_sq _ ((ENNReal.measurable_toReal.comp hMeas).comp ((hLabel i).prodMk (hLabel j)))
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ hVPM _ _) (W k).val
  change 2 * (∑ c : C, ∫ x, G c x * ‖(W k).val x‖ ^ 2 ∂exchangeSectorMeasure μ k.val) ≤ _
  rw [← integral_finsetSum _ (fun c _ ↦ hInt c), ← integral_const_mul]
  exact integral_mono ((integrable_finsetSum _ (fun c _ ↦ hInt c)).const_mul 2) hAll
    (fun x ↦ by simpa only [← Finset.sum_mul, ← mul_assoc] using mul_le_mul_of_nonneg_right (hPoint k x) (sq_nonneg _))

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
