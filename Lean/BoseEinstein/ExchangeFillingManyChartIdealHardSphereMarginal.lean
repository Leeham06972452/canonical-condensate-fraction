import BoseEinstein.ExchangeFillingManyChartIdealPhysicalFock
import BoseEinstein.ExchangeFillingManyChartIdealHardSphereArmKinetic
import BoseEinstein.ExchangeFillingManyChartIdealInputKinetic

/-! Realizability of the physical hard-sphere Fock marginal from the actual ensemble alone. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private localExchangeOutputMarginal_rankOne_eq_norm from BoseEinstein.ExchangeFillingMarginalFormClosure

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M a : SideLength} (F : ExchangeFillingNativeChartFamily C b.side M)
variable (s : SectorSpectralTrial b (.hardSphere a))
local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide b.side M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))
local notation "Label" => ManyChartIdealInputLabel s C
local notation "s₀" => (none : S)
local notation "counts" => exchangeFillingGradedArmCounts s₀
local notation "Rest" => ({t : S // t ≠ s₀} → ℕ)

local instance manyChartIdealHardSphereMarginalFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The actual outgoing hard-sphere trial exists for the original canonical
and ideal Gibbs ensembles. It shares the exact kinetic production bound
with the ideal arms before averaging and all physical entropy probes after averaging. -/
theorem exists_manyChartIdealUpper_physicalFock_with_armKinetic {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val)
    (hRange : 3 * r ≤ K / 16) (ha : a.val < 2 * r)
    (w : BoundedRepulsion) (hb : 0 < b.particles) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    let N (j : Label) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let Occ (j : Label) := ExchangeOccupations S (Fintype.card (Fin (N j)))
    let W := manyChartIdealUpperOutput F K r s w hb
    let ψ (j : Label) := auxiliaryPhysicalOccupationWave (N j) (W j)
    let P := manyChartIdealInputWeight (C := C) s M β u
    let Q (j : Label) := manyChartIdealInputNumberBySpecies (b := b) j.2
    let V := manyChartIdealInputJet s M w
    let inputKin (j : Label) := ∑ t : Option C, ∑ p : Direction (inputSpeciesBox b.side M (Q j) t), ‖(V j t).2 p‖ ^ 2
    let cost (j : Label) := ∑ p : Fin (N j) × Fin 3, ∫ z, (F.kineticWeight (F.upperScreenAngle K r) p z).toReal *
      ‖(symmetricProductJetAt b.side M (Q j) (manyChartIdealInputLabels hb j.2) (V j)).1 z‖ ^ 2
      ∂Measure.pi (fun _ : Fin (N j) ↦ inputVolume C b.side M)
    ∃ E : ∀ j, Occ j → S → ℝ, ∃ out : FockSpectralTrial b.side (.hardSphere a),
      (∀ j k, HasSum (physicalOccupationArmEnergyDiagonal a (ψ j) k.val) (E j k none)) ∧
      (∀ j k t, t ≠ none → HasSum (fun x : Occupation (k.val t) ↦ occupationKineticEnergy (side t) x *
        (localExchangeOutputMarginal (manyChartPhysicalSpectatorBasis k.val t) (exchangeSectorArmWave η k.val t (ψ j k.val))
          (localExchangeRankOne ((occupationBasis ⟨k.val t, side t⟩) x).val)).re) (E j k t)) ∧
      (∀ j k t, 0 ≤ E j k t) ∧ (∀ j, (∑ k, ∑ t, E j k t) ≤ inputKin j + cost j) ∧
      Summable (fun j ↦ P j * cost j) ∧
      (∀ n, out.numberWeight n = ∑' jd : Label × Rest, P jd.1 * ‖ψ jd.1 (counts n jd.2)‖ ^ 2) ∧
      HasSum out.weightedSectorEnergy (∑' j, P j * ∑ k, E j k none) ∧
      ∀ n (g : ConfigurationL2 ⟨n, b.side⟩), (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' j, P j * ∑' d, exchangeFillingGradedArmProbe η s₀ (ψ j) n g d := by
  intro N Occ W ψ P Q V inputKin cost
  have hRange' : 3 * r ≤ K / 4 := hRange.trans (by linarith)
  let A (j : Label) (k : Occ j) (t : S) := manyChartPhysicalSpectatorBasis (L := b.side) (M := M) k.val t
  choose E hDiag hAux hPure using fun j : Label ↦
    F.exists_manyChartIdealUpper_hardSphereArmKinetic hK hr hF hrL hrM hRange' ha s w hb j (A j)
  have hE (j : Label) (k : Occ j) (t : S) : 0 ≤ E j k t := by
    by_cases ht : t = none
    · subst t
      exact (tsum_nonneg (physicalOccupationArmEnergyDiagonal_nonneg a (ψ j) k.val)).trans_eq (hDiag j k).tsum_eq
    · apply (hAux j k t ht).nonneg
      intro x
      apply mul_nonneg (occupationKineticEnergy_nonneg _ _)
      let f := exchangeSectorArmWave η k.val t (ψ j k.val)
      let P₀ := ((occupationBasis ⟨k.val t, side t⟩) x).val
      have h := localExchangeOutputMarginal_rankOne_eq_norm (finiteMeasureL2HilbertBasis
        (volume : Measure (Configuration ⟨k.val t, side t⟩))) (A j k t) P₀ f
      exact (sq_nonneg _).trans_eq h.symm
  obtain ⟨D, _, hBound⟩ := F.exists_sum_integral_upperKineticWeight_le_countSquared hK hF hr hrL hrM hRange
  have hCost (j : Label) : cost j ≤ D * (N j : ℝ) ^ 2 :=
    hBound (Q j) (manyChartIdealInputLabels hb j.2) (V j) (manyChartIdealInputJet_isBosonic s M w j)
      (norm_manyChartIdealInputJet_wave s M w j)
  have hC₀ (j : Label) : 0 ≤ cost j := Finset.sum_nonneg (fun p _ ↦ integral_nonneg fun z ↦
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  have hP₀ := manyChartIdealInputWeight_nonneg (C := C) s M β u
  have hCount : Summable (fun j ↦ P j * (N j : ℝ) ^ 2) := by
    refine (summable_manyChartIdealInput_totalNumber_pow (C := C) s M hβ hu 2).congr (fun j ↦ ?_)
    simp only [N, manyChartIdealInputLastLabel_add_one hb j.2]
    rfl
  have hCostS : Summable (fun j ↦ P j * cost j) := by
    have h : Summable (fun j ↦ P j * (D * (N j : ℝ) ^ 2)) := (hCount.mul_left D).congr (by intro j; ring)
    exact h.of_nonneg_of_le (fun j ↦ mul_nonneg (hP₀ j) (hC₀ j)) (fun j ↦ mul_le_mul_of_nonneg_left (hCost j) (hP₀ j))
  have hKinS : Summable (fun j ↦ P j * inputKin j) := (hasSum_manyChartIdealInput_kinetic (C := C) s M w hβ hu).summable
  have hWeighted : Summable (fun j ↦ P j * ∑ k, E j k none) := by
    have h := (hKinS.add hCostS).congr (fun j ↦ (mul_add (P j) (inputKin j) (cost j)).symm)
    apply h.of_nonneg_of_le (fun j ↦ mul_nonneg (hP₀ j) (Finset.sum_nonneg fun k _ ↦ hE j k none))
    intro j
    apply mul_le_mul_of_nonneg_left _ (hP₀ j)
    exact (Finset.sum_le_sum fun k _ ↦ Finset.single_le_sum (fun t _ ↦ hE j k t) (Finset.mem_univ none)).trans (hPure j)
  obtain ⟨out, hNumber, hEnergy, hProbe⟩ :=
    F.exists_manyChartIdealUpper_physicalFock_of_pureDiagonal s hK hr hF hRange' ha.le w hb hβ hu
      (fun j k ↦ E j k none) hDiag hWeighted
  exact ⟨E, out, hDiag, hAux, hE, hPure, hCostS, hNumber, hEnergy, hProbe⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
