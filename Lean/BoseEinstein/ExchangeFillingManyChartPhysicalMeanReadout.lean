import BoseEinstein.ExchangeFillingManyChartIdealHardSphereMarginal

/-! Exact measured physical mean number and comparison to the original canonical number. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private auxiliaryPhysicalOccupationWave_apply_of_other auxiliaryPhysicalOccupationWave_apply_of_total
  from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe
open private exchangeFillingNumberLawEquiv from BoseEinstein.ExchangeFillingManyChartNativeNumberLaw
open private hasSum_prod_of_nonneg_rows from BoseEinstein.FockHusimiSpectralCost

variable {C : Type} [Fintype C] {L M : SideLength}
local notation "S" => Option (C × Bool)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (outputSpeciesSide L M t)))
local notation "μ" => outputSpeciesVolume L M (C := C)
local notation "s₀" => (none : S)
local notation "Rest" => ({t : S // t ≠ s₀} → ℕ)
local notation "counts" => exchangeFillingGradedArmCounts s₀

local instance manyChartPhysicalMeanReadoutFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The physical Fock number observable equals the Gibbs average of the
actual number observable on the finite occupation sector of each pure output. -/
theorem hasSum_manyChartPhysical_numberObservable {J : Type} {v : Interaction} (out : FockSpectralTrial L v)
    (N : J → ℕ) (W : ∀ j, ExchangeOccupationHilbertSum (I := Fin (N j)) μ) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    let ψ (j : J) := auxiliaryPhysicalOccupationWave (N j) (W j)
    let Occ (j : J) := ExchangeOccupations S (Fintype.card (Fin (N j)))
    let E (j : J) := ∑ k : Occ j, g (k.val s₀) * ‖W j k‖ ^ 2
    (∀ n, out.numberWeight n = ∑' jd : J × Rest, p jd.1 * ‖ψ jd.1 (counts n jd.2)‖ ^ 2) →
    Summable (fun j ↦ p j * E j) →
    HasSum (fun n ↦ out.numberWeight n * g n) (∑' j, p j * E j) := by
  intro ψ Occ E hNumber hEnergy
  let f (j : J) (k : S → ℕ) := g (k s₀) * ‖ψ j k‖ ^ 2
  have hRow (j : J) : HasSum (f j) (E j) := by
    let U : Set (S → ℕ) := {k | (∑ t, k t) = Fintype.card (Fin (N j))}
    have hInd : U.indicator (f j) = f j := by
      funext k
      by_cases hk : k ∈ U
      · exact indicator_of_mem hk _
      · have hZ : ψ j k = 0 := auxiliaryPhysicalOccupationWave_apply_of_other (N j) (W j) k
          (by simpa only [U, Set.mem_ofPred_eq, Fintype.card_fin] using hk)
        rw [indicator_of_notMem hk]
        simp only [f, hZ, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    have hSum : HasSum (fun k : Occ j ↦ f j k.val) (E j) := by
      apply (hasSum_fintype _).congr_fun
      intro k
      change g (k.val s₀) * ‖ψ j k.val‖ ^ 2 = g (k.val s₀) * ‖W j k‖ ^ 2
      rw [auxiliaryPhysicalOccupationWave_apply_of_total (N j) (W j) k, LinearIsometry.norm_map]
      rfl
    have hS : Summable (f j) := by
      have hOcc : Summable (fun k : U ↦ f j k.val) := hSum.summable
      have h := (summable_subtype_iff_indicator (s := U) (f := f j)).mp hOcc
      rwa [hInd] at h
    exact ((tsum_subtype U (f j)).trans (congrArg tsum hInd)).symm.trans hSum.tsum_eq ▸ hS.hasSum
  let F (ak : J × (S → ℕ)) := p ak.1 * f ak.1 ak.2
  have hF : HasSum F (∑' j, p j * E j) := hasSum_prod_of_nonneg_rows
    (fun ak ↦ mul_nonneg (hp ak.1) (mul_nonneg (hg _) (sq_nonneg _))) (fun j ↦ (hRow j).mul_left (p j)) hEnergy.hasSum
  let G (nad : ℕ × J × Rest) := p nad.2.1 * (g nad.1 * ‖ψ nad.2.1 (counts nad.1 nad.2.2)‖ ^ 2)
  have hG : HasSum G (∑' j, p j * E j) := by
    refine ((exchangeFillingNumberLawEquiv (J := J) s₀).hasSum_iff.mpr hF).congr_fun (fun z ↦ ?_)
    change p z.2.1 * (g z.1 * ‖ψ z.2.1 (counts z.1 z.2.2)‖ ^ 2) = p z.2.1 *
      (g (counts z.1 z.2.2 s₀) * ‖ψ z.2.1 (counts z.1 z.2.2)‖ ^ 2)
    rw [exchangeFillingGradedArmCounts_self]
  apply (hG.prod_fiberwise fun n ↦ (hG.summable.prod_factor n).hasSum).congr_fun
  intro n
  rw [hNumber n, ← tsum_mul_right]
  exact tsum_congr (fun jd ↦ by dsimp only [G]; ring)

set_option maxHeartbeats 900000 in
/-- A number distribution bounds the drift of its mean by the exact mean
absolute number deviation. -/
theorem abs_meanParticles_sub_le_numberDeviation {v : Interaction} (out : FockSpectralTrial L v) (c : ℝ) :
    |out.meanParticles - c| ≤ ∑' n, out.numberWeight n * |(n : ℝ) - c| := by
  let f (n : ℕ) := out.numberWeight n * ((n : ℝ) - c)
  have hN := out.number_summable
  have hP := out.numberWeight_sum
  have hS : HasSum f (out.meanParticles - c) := by
    have h := hN.hasSum.sub (hP.mul_right c)
    simpa only [FockSpectralTrial.meanParticles, one_mul, f, mul_sub] using h
  rw [← hS.tsum_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hS.summable.norm).trans_eq
    (tsum_congr fun n ↦ by
      change ‖out.numberWeight n * ((n : ℝ) - c)‖ = out.numberWeight n * |(n : ℝ) - c|
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (out.numberWeight_nonneg _)])

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
