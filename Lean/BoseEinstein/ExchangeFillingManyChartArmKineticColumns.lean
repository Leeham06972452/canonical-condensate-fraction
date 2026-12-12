import BoseEinstein.ExchangeFillingManyChartArmForm

/-! The true spectator columns preserve the exact many-chart auxiliary kinetic diagonal. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory
open scoped Classical ENNReal BigOperators InnerProductSpace

noncomputable section

variable {C : Type} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The exact kinetic diagonal of an actual selected arm is the sum of the
kinetic energies of its genuine spectator form columns. -/
theorem auxiliaryArmColumn_kineticSum (c : C) (d : Bool) (k : S → ℕ) (n : ℕ) (hn : k (some (c, d)) = n)
    (W : ExchangeSectorL2 μ k) (v : Interaction)
    {I J : Type} [Countable I] (A : HilbertBasis I ℂ (ConfigurationL2 ⟨n, M⟩))
    (B : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ k (some (c, d)))))
    (D : J → hilbertFormDomain ⟨n, M⟩ v) (hD : Summable (fun j ↦ ‖D j‖ ^ 2))
    (hCol : ∀ j, (formEmbedding ⟨n, M⟩ v (D j)).val = localExchangeOutputColumn (auxiliaryArmWave c d k n hn W) (B j)) :
    (∑' j, ∑ q : Direction ⟨n, M⟩, ‖(hilbertJetEquiv ⟨n, M⟩ (D j).val).2 q‖ ^ 2) =
      ∑' a : Occupation n, occupationKineticEnergy M a *
        (localExchangeOutputMarginal B (auxiliaryArmWave c d k n hn W)
          (localExchangeRankOne ((occupationBasis ⟨n, M⟩) a).val)).re := by
  let b : Box := ⟨n, M⟩
  let f := auxiliaryArmWave c d k n hn W
  let Q (j : J) (a : Occupation n) := occupationKineticEnergy M a *
    ‖(occupationBasis b).repr (formEmbedding b v (D j)) a‖ ^ 2
  let E (j : J) := ∑ q : Direction b, ‖(hilbertJetEquiv b (D j).val).2 q‖ ^ 2
  have hQ (j : J) : HasSum (Q j) (E j) := formEmbedding_kinetic_hasSum b v (D j)
  have hQ₀ (j : J) (a : Occupation n) : 0 ≤ Q j a := mul_nonneg (occupationKineticEnergy_nonneg M a) (sq_nonneg _)
  have hE (j : J) : 0 ≤ E j := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hES : Summable E := hD.of_nonneg_of_le hE (fun j ↦ by
    change _ ≤ ‖(D j).val‖ ^ 2
    rw [hilbertJet_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _))
  have hS : Summable (fun x : J × Occupation n ↦ Q x.1 x.2) :=
    (summable_prod_of_nonneg (fun x ↦ hQ₀ x.1 x.2)).mpr
      ⟨fun j ↦ (hQ j).summable, hES.congr (fun j ↦ (hQ j).tsum_eq.symm)⟩
  change (∑' j, E j) = _
  trans (∑' a, ∑' j, Q j a)
  · have hSwap : Summable (fun x : Occupation n × J ↦ Q x.2 x.1) :=
      (Equiv.prodComm (Occupation n) J).summable_iff.mpr hS
    have hComm : (∑' j, ∑' a, Q j a) = ∑' a, ∑' j, Q j a := hSwap.tsum_comm
    exact (tsum_congr (fun j ↦ (hQ j).tsum_eq.symm)).trans hComm
  apply tsum_congr
  intro a
  let u := ((occupationBasis b) a).val
  have hInner (j : J) : Q j a = occupationKineticEnergy M a * ‖⟪cutProductL2 u (B j), f⟫_ℂ‖ ^ 2 := by
    unfold Q
    rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner]
    change occupationKineticEnergy M a * ‖⟪u, (formEmbedding b v (D j)).val⟫_ℂ‖ ^ 2 = _
    rw [hCol j, inner_localExchangeOutputColumn]
  rw [tsum_congr hInner, tsum_mul_left, localExchangeOutputMarginal_rankOne A]

/-- The total form norm of each grouped arm is its actual outgoing mass
plus its exact kinetic diagonal. -/
theorem auxiliaryArmColumn_formNormSum (c : C) (d : Bool) (k : S → ℕ) (n : ℕ) (hn : k (some (c, d)) = n)
    (W : ExchangeSectorL2 μ k) (v : Interaction)
    {I J : Type} [Countable I] (A : HilbertBasis I ℂ (ConfigurationL2 ⟨n, M⟩))
    (B : HilbertBasis J ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ k (some (c, d)))))
    (D : J → hilbertFormDomain ⟨n, M⟩ v) (hD : Summable (fun j ↦ ‖D j‖ ^ 2))
    (hCol : ∀ j, (formEmbedding ⟨n, M⟩ v (D j)).val = localExchangeOutputColumn (auxiliaryArmWave c d k n hn W) (B j)) :
    (∑' j, ‖D j‖ ^ 2) = ‖W‖ ^ 2 + ∑' a : Occupation n, occupationKineticEnergy M a *
      (localExchangeOutputMarginal B (auxiliaryArmWave c d k n hn W)
        (localExchangeRankOne ((occupationBasis ⟨n, M⟩) a).val)).re := by
  let b : Box := ⟨n, M⟩
  let E (j : J) := ∑ q : Direction b, ‖(hilbertJetEquiv b (D j).val).2 q‖ ^ 2
  have hE (j : J) : 0 ≤ E j := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hES : Summable E := hD.of_nonneg_of_le hE (fun j ↦ by
    change _ ≤ ‖(D j).val‖ ^ 2
    rw [hilbertJet_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _))
  have hMass : Summable (fun j ↦ ‖formEmbedding b v (D j)‖ ^ 2) :=
    scatteringTrial_summable_map_normSq D hD (formEmbedding b v)
  have h (j : J) : ‖D j‖ ^ 2 = ‖formEmbedding b v (D j)‖ ^ 2 + E j := hilbertJet_norm_sq (D j).val
  rw [tsum_congr h, Summable.tsum_add hMass hES]
  exact congrArg₂ (· + ·) (auxiliaryArmColumn_mass c d k n hn W v A B D hCol)
    (auxiliaryArmColumn_kineticSum c d k n hn W v A B D hD hCol)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
