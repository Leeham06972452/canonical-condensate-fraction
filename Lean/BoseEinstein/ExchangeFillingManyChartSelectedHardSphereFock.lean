import BoseEinstein.ExchangeFillingHardSphereColumnEnergy
import BoseEinstein.ExchangeFillingManyChartNativeArmFock
import BoseEinstein.ExchangeFillingManyChartIdealAuxiliaryKinetic

/-! The actual selected hard-sphere Fock marginal from its measured exchange columns. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private hasSum_exchangeFillingLpNorm from BoseEinstein.ExchangeFillingManyChartOccupationAmbient

variable {C : Type} [Fintype C] {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (outputSpeciesSide L M t)))
variable (s₀ : Option (C × Bool))
local notation "Rest" => ({t : S // t ≠ s₀} → ℕ)
local notation "counts" => exchangeFillingGradedArmCounts s₀
local notation "B[" n "]" => Box.mk n (outputSpeciesSide L M s₀)

/-- The selected Cartesian wave at specified selected and spectator counts. -/
def hardSphereGradedArmWave (ψ : ExchangeFillingOccupationAmbient η) (n : ℕ) (d : Rest) :
    Lp ℂ 2 ((volume : Measure (Configuration B[n])).prod (exchangeSectorSpectatorMeasure η (counts n d) s₀)) :=
  exchangeFillingSelectedArmWave (outputSpeciesSide L M (C := C)) s₀ ψ (counts n d) n
    (exchangeFillingGradedArmCounts_self s₀ n d)

private theorem norm_selectedHardSphereArmWave (ψ : ExchangeFillingOccupationAmbient η)
    (k : S → ℕ) (n : ℕ) (h : k s₀ = n) :
    ‖exchangeFillingSelectedArmWave (outputSpeciesSide L M) s₀ ψ k n h‖ = ‖ψ k‖ := by
  subst n
  exact (exchangeSectorArmWave η k s₀).norm_map (ψ k)

/-- The genuine hard-sphere Eigenenergy diagonal of the actual graded selected arm. -/
def hardSphereGradedArmEnergyDiagonal (a : SideLength) (ψ : ExchangeFillingOccupationAmbient η) (n : ℕ) (d : Rest)
    (i : HardSphereEigenIndex B[n] a) : ℝ :=
  hardSphereEigenenergy B[n] a i * (localExchangeOutputMarginal (manyChartPhysicalSpectatorBasis (counts n d) s₀)
    (hardSphereGradedArmWave s₀ ψ n d) (localExchangeRankOne (hardSphereEigenvector B[n] a i).val)).re

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Exact selected Gibbs-arm marginal, including its full weighted hard-sphere
energy, particle-number law and every graded rank-one entropy test. -/
theorem exists_manyChartSelectedHardSphereFock {J : Type} (a : SideLength)
    (ψ : J → ExchangeFillingOccupationAmbient η) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hP : HasSum p 1)
    (hψ : ∀ j, ‖ψ j‖ = 1) (N : J → ℕ)
    (hTotal : ∀ j k, (∑ t, k t) ≠ N j → ψ j k = 0) (hNumber : Summable (fun j ↦ p j * (N j : ℝ)))
    (hSupp : ∀ n j (d : Rest), ∀ᵐ z ∂((volume : Measure (Configuration B[n])).prod
      (exchangeSectorSpectatorMeasure η (counts n d) s₀)),
      z.1 ∉ hardSphereDomain B[n] a.val → hardSphereGradedArmWave s₀ (ψ j) n d z = 0)
    (hSym : ∀ n j (d : Rest) (x : finiteMeasureL2BasisIndex (exchangeSectorSpectatorMeasure η (counts n d) s₀)),
      IsBosonic B[n] (localExchangeOutputColumn (hardSphereGradedArmWave s₀ (ψ j) n d)
      (manyChartPhysicalSpectatorBasis (counts n d) s₀ x)))
    (hDiag : ∀ n j (d : Rest), Summable (hardSphereGradedArmEnergyDiagonal s₀ a (ψ j) n d))
    (hWeighted : Summable (fun z : ℕ × J × Rest ↦ p z.2.1 * ∑' i, hardSphereGradedArmEnergyDiagonal s₀ a (ψ z.2.1) z.1 z.2.2 i)) :
    ∃ out : FockSpectralTrial (outputSpeciesSide L M s₀) (.hardSphere a),
      (∀ n, out.numberWeight n = ∑' jd : J × Rest, p jd.1 * ‖ψ jd.1 (counts n jd.2)‖ ^ 2) ∧
      HasSum out.weightedSectorEnergy (∑' z : ℕ × J × Rest, p z.2.1 * ∑' i, hardSphereGradedArmEnergyDiagonal s₀ a (ψ z.2.1) z.1 z.2.2 i) ∧
      ∀ n (u : ConfigurationL2 B[n]), (out.exchangeFillingExpectation (exchangeFillingFockSectorProbe n u)).re =
        ∑' j, p j * ∑' d, exchangeFillingGradedArmProbe η s₀ (ψ j) n u d := by
  let A (n : ℕ) := finiteMeasureL2HilbertBasis (volume : Measure (Configuration B[n]))
  let T (n : ℕ) (d : Rest) := finiteMeasureL2BasisIndex (exchangeSectorSpectatorMeasure η (counts n d) s₀)
  let B (n : ℕ) (_ : J) (d : Rest) := manyChartPhysicalSpectatorBasis (L := L) (M := M) (counts n d) s₀
  have hLift (n : ℕ) (j : J) (d : Rest) := exists_exchangeFillingHardSphereFormColumns B[n] a (A n) (B n j d)
    (hardSphereGradedArmWave s₀ (ψ j) n d) (hSupp n j d)
    (hSym n j d) (hDiag n j d)
  choose u hu hCol using hLift
  let E (n : ℕ) (j : J) (d : Rest) (i : T n d) := quadraticEnergy B[n] (.hardSphere a) (hilbertJetEquiv B[n] (u n j d i).val)
  have hEnergy (n : ℕ) (j : J) (d : Rest) : Summable (E n j d) := by
    apply (hu n j d).of_nonneg_of_le (fun i ↦ quadraticEnergy_nonneg B[n] _ _) (fun i ↦ ?_)
    rw [norm_sq_exchangeFillingHardSphereColumn]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hEqE (n : ℕ) (j : J) (d : Rest) : (∑' i, E n j d i) = ∑' i, hardSphereGradedArmEnergyDiagonal s₀ a (ψ j) n d i :=
    tsum_exchangeFillingHardSphereColumn_energy_eq_diagonal B[n] a (A n) (B n j d) _ _ (hCol n j d) (hDiag n j d)
  have hMass (n : ℕ) (j : J) (d : Rest) : scatteringTrialSectorMass (u n j d) = ‖ψ j (counts n d)‖ ^ 2 := by
    unfold scatteringTrialSectorMass
    simp_rw [show ∀ i : T n d, ‖formEmbedding B[n] (.hardSphere a) (u n j d i)‖ =
      ‖(formEmbedding B[n] (.hardSphere a) (u n j d i)).val‖ from fun _ ↦ rfl, hCol n j d]
    exact (hasSum_localExchangeOutputColumn_norm_sq (A n) (B n j d) (hardSphereGradedArmWave s₀ (ψ j) n d)).tsum_eq.trans
      (congrArg (· ^ (2 : ℕ)) (norm_selectedHardSphereArmWave s₀ (ψ j) (counts n d) n _))
  have hRowSq (n : ℕ) (j : J) (d : Rest) :
      (∑' i, ‖u n j d i‖ ^ 2) = ‖ψ j (counts n d)‖ ^ 2 + ∑' i, E n j d i := by
    simp_rw [norm_sq_exchangeFillingHardSphereColumn, ← show ∀ i : T n d,
      ‖formEmbedding B[n] (.hardSphere a) (u n j d i)‖ = ‖(formEmbedding B[n] (.hardSphere a) (u n j d i)).val‖ from fun _ ↦ rfl]
    rw [Summable.tsum_add (scatteringTrial_summable_map_normSq (u n j d) (hu n j d) _) (hEnergy n j d), ← hMass n j d]
    rfl
  have hWeightedE : Summable (fun z : ℕ × J × Rest ↦ p z.2.1 * ∑' i, E z.1 z.2.1 z.2.2 i) :=
    hWeighted.congr (fun z ↦ congrArg (p z.2.1 * ·) (hEqE z.1 z.2.1 z.2.2).symm)
  have hWeightedMass (n : ℕ) : Summable (fun jd : J × Rest ↦ p jd.1 * ‖ψ jd.1 (counts n jd.2)‖ ^ 2) := by
    have hInj : Function.Injective (counts n) := fun _ _ h ↦ funext fun d ↦ by
      simpa only [exchangeFillingGradedArmCounts_other] using congrFun h d.val
    have hRow (j : J) : Summable (fun d : Rest ↦ ‖ψ j (counts n d)‖ ^ 2) :=
      (hasSum_exchangeFillingLpNorm (H := fun k ↦ ExchangeSectorL2 η k) (ψ j)).summable.comp_injective hInj
    refine (summable_prod_of_nonneg (fun jd ↦ mul_nonneg (hp jd.1) (sq_nonneg _))).2
      ⟨fun j ↦ (hRow j).mul_left (p j), hP.summable.of_nonneg_of_le (fun j ↦ tsum_nonneg fun d ↦ mul_nonneg (hp j) (sq_nonneg _)) ?_⟩
    intro j
    change (∑' d : Rest, p j * ‖ψ j (counts n d)‖ ^ 2) ≤ p j
    rw [tsum_mul_left]
    apply mul_le_of_le_one_right (hp j)
    let f (k : S → ℕ) := ‖ψ j k‖ ^ 2
    have hS : HasSum f (‖ψ j‖ ^ 2) := hasSum_exchangeFillingLpNorm (H := fun k ↦ ExchangeSectorL2 η k) (ψ j)
    calc
      _ ≤ ∑' k, f k := Summable.tsum_le_tsum_of_inj (counts n) hInj
        (fun k _ ↦ show 0 ≤ f k from sq_nonneg _) (fun d ↦ show f (counts n d) ≤ f (counts n d) from le_rfl)
        (hRow j) hS.summable
      _ = 1 := by rw [hS.tsum_eq, hψ j, one_pow]
  have hForms (n : ℕ) : Summable (fun jd : J × Rest ↦ p jd.1 * ∑' i, ‖u n jd.1 jd.2 i‖ ^ 2) := by
    apply ((hWeightedMass n).add (hWeightedE.prod_factor n)).congr
    intro jd
    rw [hRowSq, mul_add]
  have hMass' := hasSum_exchangeFillingNativeArmNumberWeight η s₀ ψ p hp hP hψ
  have hNumber' := summable_exchangeFillingNativeArmNumberMoment η s₀ ψ p hp hψ N hTotal hNumber
  have hMassEq (n : ℕ) : (∑' jd : J × Rest, p jd.1 * scatteringTrialSectorMass (u n jd.1 jd.2)) =
      ∑' jd : J × Rest, p jd.1 * ‖ψ jd.1 (counts n jd.2)‖ ^ 2 :=
    tsum_congr (fun jd ↦ congrArg (p jd.1 * ·) (hMass n jd.1 jd.2))
  obtain ⟨out, hOutN, hOutE, hOutP⟩ := exists_exchangeFillingNativeArmFock (outputSpeciesSide L M) s₀ (.hardSphere a)
    ψ p hp hP.summable (fun j ↦ (hψ j).le) B u hCol hu hForms
    (hMass'.congr_fun hMassEq) (hNumber'.congr (fun n ↦ congrArg (· * (n : ℝ)) (hMassEq n).symm)) hEnergy hWeightedE.prod_factor
  refine ⟨out, fun n ↦ (hOutN n).trans (hMassEq n), ?_, hOutP⟩
  have hS := (hWeightedE.hasSum.prod_fiberwise fun n ↦ (hWeightedE.prod_factor n).hasSum).congr_fun
    (fun n ↦ hOutE n)
  have hEq : (∑' z : ℕ × J × Rest, p z.2.1 * ∑' i, E z.1 z.2.1 z.2.2 i) =
      ∑' z : ℕ × J × Rest, p z.2.1 * ∑' i, hardSphereGradedArmEnergyDiagonal s₀ a (ψ z.2.1) z.1 z.2.2 i :=
    tsum_congr (fun z ↦ congrArg (p z.2.1 * ·) (hEqE z.1 z.2.1 z.2.2))
  exact hEq ▸ hS

end
end ExchangeFillingNativeChartFamily
end BoseEinstein

