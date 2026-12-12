import BoseEinstein.ExchangeFillingAuxiliaryEnergyWave
import BoseEinstein.ExchangeFillingOutputTrialWave

/-! # The full expectation of the exchange's number-sector spectral realization -/

namespace BoseEinstein

open InnerProductSpace Set
open scoped BigOperators InnerProductSpace

noncomputable section

open private mixedLocalExpectation_summable from BoseEinstein.LocalStateCompactness

private def exchangeFillingSectorInclusion (L : SideLength) (n : ℕ) :
    BosonicL2 ⟨n, L⟩ →L[ℂ] PeriodicBosonicFock L :=
  lp.singleContinuousLinearMap ℂ (fun n : ℕ ↦ BosonicL2 ⟨n, L⟩) 2 n

/-- Compress a bounded Fock observable to its specified particle sector. -/
def exchangeFillingSectorObservable (L : SideLength) (n : ℕ)
    (A : PeriodicBosonicFock L →L[ℂ] PeriodicBosonicFock L) : BosonicL2 ⟨n, L⟩ →L[ℂ] BosonicL2 ⟨n, L⟩ :=
  (lp.evalCLM ℂ (fun n : ℕ ↦ BosonicL2 ⟨n, L⟩) 2 n).comp (A.comp (exchangeFillingSectorInclusion L n))

set_option maxHeartbeats 500000 in
private theorem exchangeFillingBlockSummand {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (A : PeriodicBosonicFock L →L[ℂ] PeriodicBosonicFock L)
    (n : {n : ℕ // 0 < s.numberWeight n}) (a : (s.sector n.1 n.2).Index) :
    let t := s.sector n.1 n.2
    let ψ := formEmbedding ⟨n.1, L⟩ v (t.state a)
    let x := s.fullSpectralVector ⟨n, a⟩
    (s.fullSpectralWeight ⟨n, a⟩ : ℂ) * ⟪x, A x⟫_ℂ =
      (s.numberWeight n : ℂ) * ((t.weight a : ℂ) * ⟪ψ, exchangeFillingSectorObservable L n A ψ⟫_ℂ) := by
  intro t ψ x
  have hx : x = lp.single 2 n.1 ψ := rfl
  have hComp : exchangeFillingSectorObservable L n.1 A ψ = (A x) n.1 := rfl
  have hInner : ⟪x, A x⟫_ℂ = ⟪ψ, (A x) n.1⟫_ℂ :=
    (congrArg (fun y : PeriodicBosonicFock L ↦ ⟪y, A x⟫_ℂ) hx).trans (lp.inner_single_left n.1 ψ (A x))
  have hWeight : s.fullSpectralWeight ⟨n, a⟩ = s.numberWeight n * t.weight a := rfl
  let z := ⟪ψ, exchangeFillingSectorObservable L n A ψ⟫_ℂ
  have hz : ⟪x, A x⟫_ℂ = z := hInner.trans (congrArg (fun y : BosonicL2 ⟨n.1, L⟩ ↦ ⟪ψ, y⟫_ℂ) hComp.symm)
  calc
    _ = ((s.numberWeight n * t.weight a : ℝ) : ℂ) * z :=
      congrArg₂ (· * ·) (congrArg Complex.ofReal hWeight) hz
    _ = _ := (congrArg (· * z) (Complex.ofReal_mul _ _)).trans (mul_assoc _ _ _)

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The Fock expectation of the output spectral realization is the sum of the
original column expectations of the compressed observables. Each zero-mass
sector has zero contribution, including when the observable mixes sectors. -/
theorem exchangeFillingFockOfColumns_expectation {L : SideLength} {v : Interaction} {C : ℕ → Type}
    (u : ∀ n, C n → hilbertFormDomain ⟨n, L⟩ v)
    (hu : ∀ n, Summable (fun i ↦ ‖u n i‖ ^ 2))
    (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (u n)) 1)
    (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (u n) * (n : ℝ)))
    (A : PeriodicBosonicFock L →L[ℂ] PeriodicBosonicFock L) :
    (exchangeFillingFockOfColumns u hu hMass hNumber).exchangeFillingExpectation A =
      ∑' n, exchangeColumnExpectation (formEmbedding ⟨n, L⟩ v ∘ u n) (exchangeFillingSectorObservable L n A) := by
  let s := exchangeFillingFockOfColumns u hu hMass hNumber
  let q (a : s.FullSpectralIndex) :=
    (s.fullSpectralWeight a : ℂ) * ⟪s.fullSpectralVector a, A (s.fullSpectralVector a)⟫_ℂ
  let R (n : ℕ) := exchangeColumnExpectation (formEmbedding ⟨n, L⟩ v ∘ u n) (exchangeFillingSectorObservable L n A)
  have hVector (a : s.FullSpectralIndex) : ‖s.fullSpectralVector a‖ ≤ 1 :=
    (s.orthonormal_fullSpectralVector.norm_eq_one a).le
  have hEval : s.exchangeFillingExpectation A = ∑' a, q a :=
    mixedLocalExpectation_apply _ _ s.fullSpectralWeight_nonneg s.fullSpectralWeight_hasSum.summable hVector A
  have hQ : Summable q :=
    (ContinuousLinearMap.apply ℂ ℂ A).summable (mixedLocalExpectation_summable _ _
      s.fullSpectralWeight_nonneg s.fullSpectralWeight_hasSum.summable hVector)
  have hSector (n : {n : ℕ // 0 < s.numberWeight n}) : (∑' a : (s.sector n.1 n.2).Index, q ⟨n, a⟩) = R n := by
    let m := scatteringTrialSectorMass (u n)
    let t := s.sector n.1 n.2
    let B := exchangeFillingSectorObservable L n A
    let ψ := formEmbedding ⟨n.1, L⟩ v ∘ t.state
    have hNorm (a : t.Index) : ‖ψ a‖ ≤ 1 := (t.orthonormal_state.norm_eq_one a).le
    have hSectorEval := mixedLocalExpectation_apply t.weight ψ t.weight_nonneg t.weight_sum.summable hNorm B
    calc
      _ = ∑' a : t.Index, (m : ℂ) * ((t.weight a : ℂ) * ⟪ψ a, B (ψ a)⟫_ℂ) :=
        tsum_congr (exchangeFillingBlockSummand s A n)
      _ = (m : ℂ) * mixedLocalExpectation t.weight ψ B := by rw [hSectorEval, tsum_mul_left]
      _ = _ := exchangeFillingSectorTrial_expectation (u n) (hu n) n.2 B
  have hKeep : Function.support R ⊆ range (fun n : {n : ℕ // 0 < s.numberWeight n} ↦ n.1) := by
    intro n hn
    by_cases h : 0 < s.numberWeight n
    · exact ⟨⟨n, h⟩, rfl⟩
    · have hMassNonneg : 0 ≤ scatteringTrialSectorMass (u n) := tsum_nonneg (fun _ ↦ sq_nonneg _)
      have hz : scatteringTrialSectorMass (u n) = 0 := le_antisymm (le_of_not_gt h) hMassNonneg
      let w := formEmbedding ⟨n, L⟩ v ∘ u n
      have hS : Summable (fun a ↦ ‖w a‖ ^ 2) := scatteringTrial_summable_map_normSq (u n) (hu n) _
      have hSum : HasSum (fun a ↦ ‖w a‖ ^ 2) (scatteringTrialSectorMass (u n)) := hS.hasSum
      rw [hz] at hSum
      have hZero (i : C n) : w i = 0 := by
        have hi := le_hasSum hSum i (fun j _ ↦ sq_nonneg ‖w j‖)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))
      have hR : R n = 0 := by
        let _ : CompleteSpace (BosonicL2 ⟨n, L⟩) := (isClosed_bosonicSubmodule ⟨n, L⟩).isComplete.completeSpace_coe
        change exchangeColumnExpectation w _ = _
        rw [exchangeColumnExpectation_apply w hS]
        simp only [hZero, inner_zero_left, tsum_zero]
      exact False.elim (hn hR)
  change s.exchangeFillingExpectation A = ∑' n, R n
  rw [hEval, hQ.tsum_sigma' (fun n ↦ hQ.sigma_factor n)]
  exact (tsum_congr hSector).trans ((Subtype.val_injective (p := fun n ↦ 0 < s.numberWeight n)).tsum_eq hKeep)

end
end BoseEinstein
