import BoseEinstein.ExchangeFillingManyChartPhysicalKineticReadout
import BoseEinstein.ExchangeFillingManyChartIdealPhysicalGradedSupport
import BoseEinstein.ExchangeFillingManyChartIdealNumberMoment

/-! Actual hard-sphere canonical physical marginal with its exact weighted spectral trace. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private auxiliaryPhysicalOccupationWave_apply_of_other from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M a : SideLength} (F : ExchangeFillingNativeChartFamily C b.side M)
variable (s : SectorSpectralTrial b (.hardSphere a))
local notation "S" => Option (C × Bool)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (outputSpeciesSide b.side M t)))
local notation "s₀" => (none : S)
local notation "counts" => exchangeFillingGradedArmCounts s₀
local notation "Rest" => ({t : S // t ≠ s₀} → ℕ)
local notation "Label" => ManyChartIdealInputLabel s C

local instance manyChartIdealPhysicalFockFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1950000 in
/-- The true hard-sphere physical output Fock trial with its exact pure Gibbs
spectral energy, number weights, and measured probes, from the already finite
hard-sphere occupation diagonals on that same native wave. -/
theorem exists_manyChartIdealUpper_physicalFock_of_pureDiagonal {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hRange : 3 * r ≤ K / 4) (ha : a.val ≤ 2 * r)
    (w : BoundedRepulsion) (hb : 0 < b.particles) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    let N (j : Label) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb
    let ψ (j : Label) := auxiliaryPhysicalOccupationWave (N j) (W j)
    let P := manyChartIdealInputWeight (C := C) s M β u
    ∀ E : ∀ j, ExchangeOccupations S (Fintype.card (Fin (N j))) → ℝ,
    (∀ j k, HasSum (physicalOccupationArmEnergyDiagonal a (ψ j) k.val) (E j k)) →
    Summable (fun j ↦ P j * ∑ k, E j k) →
    ∃ out : FockSpectralTrial b.side (.hardSphere a),
      (∀ n, out.numberWeight n = ∑' jd : Label × Rest, P jd.1 * ‖ψ jd.1 (counts n jd.2)‖ ^ 2) ∧
      HasSum out.weightedSectorEnergy (∑' j, P j * ∑ k, E j k) ∧
      ∀ n (g : ConfigurationL2 ⟨n, b.side⟩), (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' j, P j * ∑' d, exchangeFillingGradedArmProbe η s₀ (ψ j) n g d := by
  intro N W ψ P E hE hW
  have hP0 := manyChartIdealInputWeight_nonneg (C := C) s M β u
  have hP := manyChartIdealInputWeight_hasSum (C := C) s M hβ hu
  have hψ (j : Label) : ‖ψ j‖ = 1 :=
    (norm_auxiliaryPhysicalOccupationWave (N j) (W j)).trans (norm_manyChartIdealUpperOutput F K r s w hb j)
  have hTotal (j : Label) (k : S → ℕ) (hk : (∑ t, k t) ≠ N j) : ψ j k = 0 :=
    auxiliaryPhysicalOccupationWave_apply_of_other (N j) (W j) k hk
  have hNumber : Summable (fun j ↦ P j * (N j : ℝ)) := by
    have hN := summable_manyChartIdealInput_totalNumber_pow (C := C) s M hβ hu 1
    refine hN.congr (fun j ↦ ?_)
    simp only [N, manyChartIdealInputLastLabel_add_one hb j.2, pow_one]
    rfl
  obtain ⟨hD, hWeighted⟩ := hasSum_physicalGradedArmEnergy_weighted a N W P hP0 E hE hW
  obtain ⟨out, hMass, hEnergy, hProbe⟩ := exists_manyChartPhysicalHardSphereFock a ψ P hP0 hP hψ N hTotal hNumber
    (fun n j d ↦ (F.manyChartIdealUpper_physicalGradedSupport hK hr hF hRange ha s w hb j n d).1)
    (fun n j d ↦ (F.manyChartIdealUpper_physicalGradedSupport hK hr hF hRange ha s w hb j n d).2)
    hD hWeighted.summable
  exact ⟨out, hMass, hWeighted.tsum_eq ▸ hEnergy, hProbe⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
