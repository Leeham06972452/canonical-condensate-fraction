import BoseEinstein.ExchangeFillingManyChartArmKineticColumns
import BoseEinstein.ExchangeFillingManyChartMixedArmMass
import BoseEinstein.ExchangeFillingBoundedOutputEnergy

/-! The finite measured native kinetic charge suffices for all mixed arm form moments. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory
open scoped Classical ENNReal BigOperators InnerProductSpace

open private exchangeFillingMixedArmColumn from BoseEinstein.ExchangeFillingMixedArmColumns
open private hasSum_exchangeMixedColumnRows from BoseEinstein.ExchangeFillingMixedArmColumns

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

private theorem kineticOfMixedArmColumn_eq {I : ℕ → Type} {J : ∀ n, I n → Type}
    (v : Interaction) (w : ∀ n, I n → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    (D : ∀ n i, J n i → hilbertFormDomain ⟨n, M⟩ v) (n : ℕ) (z : Σ i, J n i) :
    (∑ q : Direction ⟨n, M⟩, ‖(hilbertJetEquiv ⟨n, M⟩ (exchangeFillingMixedArmColumn w D n z).val).2 q‖ ^ 2) =
      w n z.1 * ∑ q : Direction ⟨n, M⟩, ‖(hilbertJetEquiv ⟨n, M⟩ (D n z.1 z.2).val).2 q‖ ^ 2 := by
  let a : ℂ := Real.sqrt (w n z.1)
  have ha : ‖a‖ ^ 2 = w n z.1 := by
    dsimp [a]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw n z.1)]
  change (∑ q : Direction ⟨n, M⟩, ‖(hilbertJetEquiv ⟨n, M⟩ (a • (D n z.1 z.2).val)).2 q‖ ^ 2) = _
  rw [map_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  change ‖a • (hilbertJetEquiv ⟨n, M⟩ (D n z.1 z.2).val).2 q‖ ^ 2 = _
  rw [norm_smul, mul_pow, ha]

set_option maxHeartbeats 2100000 in
/-- One bound on the true weighted grouped kinetic diagonals gives both
the form-domain row summability and the total actual mixed kinetic moment. -/
theorem auxiliaryMixedColumns_formRows_and_kinetic
    (c : C) (d : Bool) {I : Type} (N : I → ℕ) (p : I → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp : HasSum p 1)
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hW : ∀ i, ‖W i‖ = 1)
    (v : Interaction) :
    let s : S := some (c, d)
    let Z := Σ i : I, ExchangeOccupations S (Fintype.card (Fin (N i)))
    let F (n : ℕ) := ExchangeMixedArmFiber N s n
    let w (n : ℕ) (z : F n) := p z.val.1
    ∀ {K : ℕ → Type} [∀ n, Countable (K n)] {J : ∀ n, F n → Type},
    ∀ (_A : ∀ n, HilbertBasis (K n) ℂ (ConfigurationL2 ⟨n, M⟩))
      (B : ∀ n (z : F n), HilbertBasis (J n z) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ z.val.2.val s)))
      (D : ∀ n z, J n z → hilbertFormDomain ⟨n, M⟩ v),
      (∀ n z j, (formEmbedding ⟨n, M⟩ v (D n z j)).val =
        localExchangeOutputColumn (auxiliaryArmWave c d z.val.2.val n z.property (W z.val.1 z.val.2).val) (B n z j)) →
      (∀ n z, Summable (fun j ↦ ‖D n z j‖ ^ 2)) →
      ∀ (diag : Z → ℝ),
      (∀ n (z : F n), (∑' j, ∑ q : Direction ⟨n, M⟩, ‖(hilbertJetEquiv ⟨n, M⟩ (D n z j).val).2 q‖ ^ 2) = diag z.val) →
      Summable (fun z : Z ↦ p z.1 * diag z) →
      let g : ∀ n, (Σ z : F n, J n z) → hilbertFormDomain ⟨n, M⟩ v := exchangeFillingMixedArmColumn w D
      (∀ n, Summable (fun z ↦ w n z * ∑' j, ‖D n z j‖ ^ 2)) ∧
        Summable (fun n ↦ ∑' j, ∑ q : Direction ⟨n, M⟩, ‖(hilbertJetEquiv ⟨n, M⟩ (g n j).val).2 q‖ ^ 2) := by
  intro s Z F w K _ J A B D hD hDS diag hK hDiag g
  have hRows (n : ℕ) : Summable (fun z : F n ↦ w n z * diag z.val) := hDiag.comp_injective Subtype.val_injective
  have hN := exchangeFillingMixedArm_occupationMass μ N s p hp₀ hp W hW
  have hKinRows (n : ℕ) (z : F n) : Summable (fun j ↦
      ∑ q : Direction ⟨n, M⟩, ‖(hilbertJetEquiv ⟨n, M⟩ (D n z j).val).2 q‖ ^ 2) :=
    (hDS n z).of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (fun j ↦ by
      change _ ≤ ‖(D n z j).val‖ ^ 2
      rw [hilbertJet_norm_sq]
      exact le_add_of_nonneg_left (sq_nonneg _))
  have hForm (n : ℕ) (z : F n) : (∑' j, ‖D n z j‖ ^ 2) = ‖W z.val.1 z.val.2‖ ^ 2 + diag z.val := by
    let b : Box := ⟨n, M⟩
    let E (j : J n z) := ∑ q : Direction b, ‖(hilbertJetEquiv b (D n z j).val).2 q‖ ^ 2
    have hMw := scatteringTrial_summable_map_normSq (D n z) (hDS n z) (formEmbedding b v)
    have hTerm (j : J n z) : ‖D n z j‖ ^ 2 = ‖formEmbedding b v (D n z j)‖ ^ 2 + E j :=
      hilbertJet_norm_sq (D n z j).val
    rw [tsum_congr hTerm, Summable.tsum_add hMw (hKinRows n z)]
    exact congrArg₂ (· + ·) (auxiliaryArmColumn_mass c d z.val.2.val n z.property (W z.val.1 z.val.2).val
      v (A n) (B n z) (D n z) (hD n z)) (hK n z)
  refine ⟨fun n ↦ ((hN.1 n).add (hRows n)).congr (fun z ↦ by rw [hForm, mul_add]), ?_⟩
  have hG (n : ℕ) : (∑' j, ∑ q : Direction ⟨n, M⟩, ‖(hilbertJetEquiv ⟨n, M⟩ (g n j).val).2 q‖ ^ 2) =
      ∑' z : F n, w n z * diag z.val := by
    let E (i : F n) (j : J n i) := ∑ q : Direction ⟨n, M⟩, ‖(hilbertJetEquiv ⟨n, M⟩ (D n i j).val).2 q‖ ^ 2
    have h := hasSum_exchangeMixedColumnRows (w n) (fun z ↦ hp₀ z.val.1) E
      (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (hKinRows n)
      ((hRows n).congr (fun z ↦ congrArg (w n z * ·) (hK n z).symm))
    exact (tsum_congr (fun j ↦ kineticOfMixedArmColumn_eq v w (fun _ z ↦ hp₀ z.val.1) D n j)).trans
      (h.tsum_eq.trans (tsum_congr (fun z ↦ congrArg (w n z * ·) (hK n z))))
  exact (hDiag.hasSum.tsum_fiberwise (fun z ↦ z.2.val s)).summable.congr (fun n ↦ (hG n).symm)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
