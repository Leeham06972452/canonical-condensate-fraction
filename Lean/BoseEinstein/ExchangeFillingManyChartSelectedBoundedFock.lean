import BoseEinstein.ExchangeFillingManyChartSelectedBoundedFormEnergy
import BoseEinstein.ExchangeFillingManyChartSelectedHardSphereFock
import BoseEinstein.ExchangeFillingManyChartPhysicalFock

/-! The measured bounded selected Fock arm and its exact joint energy trace. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical BigOperators InnerProductSpace

open private hasSum_exchangeFillingLpNorm from BoseEinstein.ExchangeFillingManyChartOccupationAmbient
open private exchangeFillingNumberLawEquiv from BoseEinstein.ExchangeFillingManyChartNativeNumberLaw
open private localExchangeOutputMarginal_rankOne_eq_norm from BoseEinstein.ExchangeFillingMarginalFormClosure
open private norm_selectedHardSphereArmWave from BoseEinstein.ExchangeFillingManyChartSelectedHardSphereFock

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))
variable (s₀ : Option (C × Bool))
local notation "counts" => exchangeFillingGradedArmCounts s₀
local notation "Rest" => ({t : S // t ≠ s₀} → ℕ)

/-- Fourier kinetic coefficient of the exact measured selected occupation arm. -/
def manyChartSelectedBoundedKineticDiagonal (ψ : ExchangeFillingOccupationAmbient η) (k : S → ℕ)
    (i : Occupation (k s₀)) : ℝ :=
  occupationKineticEnergy (side s₀) i *
    (localExchangeOutputMarginal (manyChartPhysicalSpectatorBasis k s₀)
      (exchangeSectorArmWave η k s₀ (ψ k))
      (localExchangeRankOne ((occupationBasis ⟨k s₀, side s₀⟩) i).val)).re

/-- Full selected energy measured in its original output occupation coordinates. -/
def manyChartSelectedBoundedOccupationEnergy (v : BoundedRepulsion)
    (ψ : ExchangeFillingOccupationAmbient η) (k : S → ℕ) : ℝ :=
  (∑' i, manyChartSelectedBoundedKineticDiagonal s₀ ψ k i) +
    ∫ x, (Interaction.bounded v).pairEnergy ⟨k s₀, side s₀⟩ (x s₀) * ‖ψ k x‖ ^ 2 ∂exchangeSectorMeasure η k

set_option backward.isDefEq.respectTransparency false in
private theorem tsum_manyChartSelectedBoundedKinetic_le_energy (v : BoundedRepulsion)
    (ψ : ExchangeFillingOccupationAmbient η) (k : S → ℕ) :
    (∑' i, manyChartSelectedBoundedKineticDiagonal s₀ ψ k i) ≤ manyChartSelectedBoundedOccupationEnergy s₀ v ψ k := by
  unfold manyChartSelectedBoundedOccupationEnergy
  apply le_add_of_nonneg_right
  apply integral_nonneg
  intro x
  exact mul_nonneg ((Interaction.bounded v).pairEnergy_nonneg ⟨k s₀, side s₀⟩ (x s₀)) (sq_nonneg ‖ψ k x‖)

set_option backward.isDefEq.respectTransparency false in
private theorem manyChartSelectedBoundedKineticDiagonal_nonneg (ψ : ExchangeFillingOccupationAmbient η)
    (k : S → ℕ) (i : Occupation (k s₀)) :
    0 ≤ manyChartSelectedBoundedKineticDiagonal s₀ ψ k i := by
  unfold manyChartSelectedBoundedKineticDiagonal
  apply mul_nonneg (occupationKineticEnergy_nonneg _ _)
  have h := localExchangeOutputMarginal_rankOne_eq_norm
    (finiteMeasureL2HilbertBasis (volume : Measure (Configuration ⟨k s₀, side s₀⟩)))
    (manyChartPhysicalSpectatorBasis (L := L) (M := M) k s₀) ((occupationBasis ⟨k s₀, side s₀⟩) i).val
    (exchangeSectorArmWave η k s₀ (ψ k))
  exact (sq_nonneg _).trans_eq h.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The actual selected arm has a Fock spectral trial on its original bounded
Hamiltonian. Its weighted energy, sector-number law, and all rank-one probes
are computed from the same occupation amplitudes. -/
theorem exists_manyChartSelectedBoundedFock {J : Type} (v : BoundedRepulsion)
    (ψ : J → ExchangeFillingOccupationAmbient η) (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hP : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (N : J → ℕ) (hTotal : ∀ j k, (∑ t, k t) ≠ N j → ψ j k = 0)
    (hNumber : Summable (fun j ↦ p j * (N j : ℝ)))
    (hSym : ∀ j k, ψ j k ∈ exchangeBosonicSector η k)
    (hK : ∀ j k, Summable (manyChartSelectedBoundedKineticDiagonal s₀ (ψ j) k))
    (hEnergy : Summable (fun z : J × (S → ℕ) ↦ p z.1 * manyChartSelectedBoundedOccupationEnergy s₀ v (ψ z.1) z.2)) :
    ∃ out : FockSpectralTrial (side s₀) (.bounded v),
      (∀ n, out.numberWeight n = ∑' jd : J × Rest, p jd.1 * ‖ψ jd.1 (counts n jd.2)‖ ^ 2) ∧
      HasSum out.weightedSectorEnergy
        (∑' z : J × (S → ℕ), p z.1 * manyChartSelectedBoundedOccupationEnergy s₀ v (ψ z.1) z.2) ∧
      ∀ n (g : ConfigurationL2 ⟨n, side s₀⟩),
        (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
          ∑' j, p j * ∑' d, exchangeFillingGradedArmProbe η s₀ (ψ j) n g d := by
  let A (n : ℕ) := finiteMeasureL2HilbertBasis (volume : Measure (Configuration ⟨n, side s₀⟩))
  let T (n : ℕ) (d : Rest) := finiteMeasureL2BasisIndex (exchangeSectorSpectatorMeasure η (counts n d) s₀)
  let B (n : ℕ) (_ : J) (d : Rest) := manyChartPhysicalSpectatorBasis (L := L) (M := M) (counts n d) s₀
  let K (j : J) (k : S → ℕ) := ∑' i, manyChartSelectedBoundedKineticDiagonal s₀ (ψ j) k i
  let E (j : J) (k : S → ℕ) := manyChartSelectedBoundedOccupationEnergy s₀ v (ψ j) k
  have hLift (n : ℕ) (j : J) (d : Rest) :
      ∃ D : T n d → hilbertFormDomain ⟨n, side s₀⟩ (.bounded v), Summable (fun i ↦ ‖D i‖ ^ 2) ∧
        (∀ i, (formEmbedding ⟨n, side s₀⟩ (.bounded v) (D i)).val =
          localExchangeOutputColumn (hardSphereGradedArmWave s₀ (ψ j) n d) (B n j d i)) ∧
        HasSum (fun i ↦ quadraticEnergy ⟨n, side s₀⟩ (.bounded v) (hilbertJetEquiv ⟨n, side s₀⟩ (D i).val))
          (E j (counts n d)) ∧
        (∑' i, ‖D i‖ ^ 2) = ‖ψ j (counts n d)‖ ^ 2 + K j (counts n d) := by
    let k := counts n d
    have hkn : k s₀ = n := exchangeFillingGradedArmCounts_self s₀ n d
    change ∃ D : finiteMeasureL2BasisIndex (exchangeSectorSpectatorMeasure η k s₀) →
        hilbertFormDomain ⟨n, side s₀⟩ (.bounded v), _
    have hTransfer : ∀ (k' : S → ℕ) (n' : ℕ), ∀ h : k' s₀ = n',
        ∃ D : finiteMeasureL2BasisIndex (exchangeSectorSpectatorMeasure η k' s₀) →
          hilbertFormDomain ⟨n', side s₀⟩ (.bounded v), Summable (fun i ↦ ‖D i‖ ^ 2) ∧
          (∀ i, (formEmbedding ⟨n', side s₀⟩ (.bounded v) (D i)).val =
            localExchangeOutputColumn (exchangeFillingSelectedArmWave side s₀ (ψ j) k' n' h)
              (manyChartPhysicalSpectatorBasis (L := L) (M := M) k' s₀ i)) ∧
          HasSum (fun i ↦ quadraticEnergy ⟨n', side s₀⟩ (.bounded v) (hilbertJetEquiv ⟨n', side s₀⟩ (D i).val)) (E j k') ∧
          (∑' i, ‖D i‖ ^ 2) = ‖ψ j k'‖ ^ 2 + K j k' := by
      intro k' n' h
      subst n'
      exact exists_manyChartSelectedBoundedArmFormEnergy s₀ k' v ⟨ψ j k', hSym j k'⟩ (hK j k')
    exact hTransfer k n hkn
  choose u hu hCol hE hNorm using hLift
  let e := exchangeFillingNumberLawEquiv (J := J) s₀
  let Em (z : ℕ × J × Rest) := p z.2.1 * E z.2.1 (counts z.1 z.2.2)
  have hTotalE : HasSum Em (∑' z : J × (S → ℕ), p z.1 * E z.1 z.2) :=
    e.hasSum_iff.mpr hEnergy.hasSum
  have hMassS : Summable (fun z : ℕ × J × Rest ↦ p z.2.1 * ‖ψ z.2.1 (counts z.1 z.2.2)‖ ^ 2) := by
    change Summable ((fun z : J × (S → ℕ) ↦ p z.1 * ‖ψ z.1 z.2‖ ^ 2) ∘ e)
    apply e.summable_iff.mpr
    apply (summable_prod_of_nonneg (fun z : J × (S → ℕ) ↦ mul_nonneg (hp z.1) (sq_nonneg ‖ψ z.1 z.2‖))).2
    have h (j : J) : HasSum (fun k : S → ℕ ↦ p j * ‖ψ j k‖ ^ 2) (p j) := by
      simpa only [hψ j, one_pow, mul_one] using
        (hasSum_exchangeFillingLpNorm (H := fun k ↦ ExchangeSectorL2 η k) (ψ j)).mul_left (p j)
    exact ⟨fun j ↦ (h j).summable, hP.summable.congr (fun j ↦ (h j).tsum_eq.symm)⟩
  have hForms (n : ℕ) : Summable (fun jd : J × Rest ↦ p jd.1 * ∑' i, ‖u n jd.1 jd.2 i‖ ^ 2) := by
    apply ((hMassS.prod_factor n).add (hTotalE.summable.prod_factor n)).of_nonneg_of_le
      (fun jd ↦ mul_nonneg (hp jd.1) (tsum_nonneg (fun _ ↦ sq_nonneg _)))
    intro jd
    rw [hNorm n jd.1 jd.2, mul_add]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (hp jd.1)
    exact tsum_manyChartSelectedBoundedKinetic_le_energy s₀ v (ψ jd.1) (counts n jd.2)
  have hMassEq (n : ℕ) (j : J) (d : Rest) : scatteringTrialSectorMass (u n j d) =
      ‖ψ j (counts n d)‖ ^ 2 := by
    unfold scatteringTrialSectorMass
    simp_rw [show ∀ i : T n d, ‖formEmbedding ⟨n, side s₀⟩ (.bounded v) (u n j d i)‖ =
      ‖(formEmbedding ⟨n, side s₀⟩ (.bounded v) (u n j d i)).val‖ from fun _ ↦ rfl, hCol]
    have hForm := (hasSum_localExchangeOutputColumn_norm_sq (A n) (B n j d) (hardSphereGradedArmWave s₀ (ψ j) n d)).tsum_eq
    exact hForm.trans (congrArg (· ^ (2 : ℕ))
      (norm_selectedHardSphereArmWave s₀ (ψ j) (counts n d) n (exchangeFillingGradedArmCounts_self s₀ n d)))
  have hM (n : ℕ) : (∑' jd : J × Rest, p jd.1 * scatteringTrialSectorMass (u n jd.1 jd.2)) =
      ∑' jd : J × Rest, p jd.1 * ‖ψ jd.1 (counts n jd.2)‖ ^ 2 :=
    tsum_congr (fun jd ↦ congrArg (p jd.1 * ·) (hMassEq n jd.1 jd.2))
  have hMass := (hasSum_exchangeFillingNativeArmNumberWeight η s₀ ψ p hp hP hψ).congr_fun hM
  have hN := (summable_exchangeFillingNativeArmNumberMoment η s₀ ψ p hp hψ N hTotal hNumber).congr
    (fun n ↦ congrArg (· * (n : ℝ)) (hM n).symm)
  have hErow (n : ℕ) := (hTotalE.summable.prod_factor n).congr (fun jd ↦
    congrArg (p jd.1 * ·) (hE n jd.1 jd.2).tsum_eq.symm)
  obtain ⟨out, hOutN, hOutE, hOutP⟩ := exists_exchangeFillingNativeArmFock side s₀ (.bounded v)
    ψ p hp hP.summable (fun j ↦ (hψ j).le) B u hCol hu hForms hMass hN
      (fun n j d ↦ (hE n j d).summable) hErow
  refine ⟨out, fun n ↦ (hOutN n).trans (hM n), ?_, hOutP⟩
  refine (hTotalE.prod_fiberwise (fun n ↦ (hTotalE.summable.prod_factor n).hasSum)).congr_fun (fun n ↦ ?_)
  exact (hOutE n).trans (tsum_congr (fun jd ↦ congrArg (p jd.1 * ·) (hE n jd.1 jd.2).tsum_eq))

end
end ExchangeFillingNativeChartFamily
end BoseEinstein

