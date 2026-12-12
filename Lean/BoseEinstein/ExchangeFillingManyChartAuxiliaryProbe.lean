import BoseEinstein.ExchangeFillingManyChartAuxiliaryGridTrial
import BoseEinstein.ExchangeFillingManyChartPhysicalProbe

/-! Exact rank-one trace of the same native auxiliary Fock columns used for the plateau. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Filter Set
open scoped Classical ENNReal BigOperators InnerProductSpace

open private exchangeFillingMixedArmColumn from BoseEinstein.ExchangeFillingMixedArmColumns

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

/-- The intrinsic rank-one probe in the genuine native arm, read directly
by taking its partial inner product over the selected torus. -/
def auxiliaryArmRankOneProbe (c : C) (d : Bool) (k : S → ℕ) (n : ℕ) (hn : k (some (c, d)) = n)
    (W : ExchangeSectorL2 μ k) (u : ConfigurationL2 ⟨n, M⟩) : ℝ :=
  ‖partialInnerProductL u (auxiliaryArmWave c d k n hn W)‖ ^ 2

set_option maxHeartbeats 2400000 in
/-- The true spectral trial chosen by mixing native spectator columns has
the exact intrinsic rank-one probe in every number sector. -/
theorem auxiliaryMixedColumns_rankOne
    (c : C) (d : Bool) {I : Type} (N : I → ℕ) (p : I → ℝ) (hp₀ : ∀ i, 0 ≤ p i)
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (v : Interaction) :
    let s : S := some (c, d)
    let F (n : ℕ) := ExchangeMixedArmFiber N s n
    let w (n : ℕ) (z : F n) := p z.val.1
    ∀ {J : ∀ n, F n → Type}
      (B : ∀ n (z : F n), HilbertBasis (J n z) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ z.val.2.val s)))
      (D : ∀ n z, J n z → hilbertFormDomain ⟨n, M⟩ v),
      (∀ n z j, (formEmbedding ⟨n, M⟩ v (D n z j)).val =
        localExchangeOutputColumn (auxiliaryArmWave c d z.val.2.val n z.property (W z.val.1 z.val.2).val) (B n z j)) →
      let g : ∀ n, (Σ z : F n, J n z) → hilbertFormDomain ⟨n, M⟩ v := exchangeFillingMixedArmColumn w D
      ∀ (hForm : ∀ n, Summable (fun j ↦ ‖g n j‖ ^ 2))
        (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (g n)) 1)
        (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (g n) * (n : ℝ)))
        (n : ℕ) (u : ConfigurationL2 ⟨n, M⟩),
        ((exchangeFillingFockOfColumns g hForm hMass hNumber).exchangeFillingExpectation (exchangeFillingFockSectorProbe n u)).re =
          ∑' z : F n, w n z * auxiliaryArmRankOneProbe c d z.val.2.val n z.property (W z.val.1 z.val.2).val u := by
  intro s F w J B D hD g hForm hMass hNumber n u
  let U := exchangeFillingFockOfColumns g hForm hMass hNumber
  let A := exchangeFillingFockSectorProbe n u
  let emb (m : ℕ) := formEmbedding ⟨m, M⟩ v
  let x (m : ℕ) (j : Σ z : F m, J m z) := emb m (g m j)
  have hX (m : ℕ) : Summable (fun j ↦ ‖x m j‖ ^ 2) := scatteringTrial_summable_map_normSq (g m) (hForm m) (emb m)
  let T (z : F n) (j : J n z) := ‖⟪u, (emb n (D n z j)).val⟫_ℂ‖ ^ 2
  let Q (j : Σ z : F n, J n z) := ‖⟪u, (x n j).val⟫_ℂ‖ ^ 2
  have hT (z : F n) : HasSum (T z) (auxiliaryArmRankOneProbe c d z.val.2.val n z.property (W z.val.1 z.val.2).val u) := by
    refine (hasSum_localExchangeOutputColumn_probe (B n z)
      (auxiliaryArmWave c d z.val.2.val n z.property (W z.val.1 z.val.2).val) u).congr_fun ?_
    intro j
    exact congrArg (fun v ↦ ‖⟪u, v⟫_ℂ‖ ^ 2) (hD n z j)
  have hQ₀ (j : Σ z : F n, J n z) : 0 ≤ Q j := sq_nonneg _
  have hQS : Summable Q := ((hX n).mul_left (‖u‖ ^ 2)).of_nonneg_of_le hQ₀ (fun j ↦ by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u (x n j).val) 2)
  have hQ (j : Σ z : F n, J n z) : Q j = w n j.1 * T j.1 j.2 := by
    have hx : (x n j).val = (Real.sqrt (w n j.1) : ℂ) • (emb n (D n j.1 j.2)).val :=
      congrArg Subtype.val (map_smul (emb n) _ _)
    unfold Q T
    rw [hx, inner_smul_right, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hp₀ j.1.val.1)]
  change (U.exchangeFillingExpectation A).re = _
  rw [show U.exchangeFillingExpectation A = _ from exchangeFillingFockOfColumns_expectation g hForm hMass hNumber A]
  rw [tsum_eq_single n]
  · let _ : CompleteSpace (BosonicL2 ⟨n, M⟩) := (isClosed_bosonicSubmodule ⟨n, M⟩).isComplete.completeSpace_coe
    change (exchangeColumnExpectation (x n) (exchangeFillingSectorObservable M n A)).re = _
    rw [exchangeColumnExpectation_apply (x n) (hX n)]
    simp_rw [show A = exchangeFillingFockSectorProbe n u from rfl, inner_exchangeFillingSectorObservable_probe_same]
    refine (Complex.reCLM.map_tsum (hQS.hasSum.mapL Complex.ofRealCLM).summable).trans ?_
    change (∑' j, Q j) = _
    rw [tsum_congr hQ, (hQS.congr hQ).tsum_sigma' (fun z ↦ (hT z).summable.mul_left (w n z))]
    simp only [tsum_mul_left, (hT _).tsum_eq]
  · intro m hm
    exact exchangeColumnExpectation_eq_zero_of_otherNumber M hm.symm u (x m) (hX m)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
