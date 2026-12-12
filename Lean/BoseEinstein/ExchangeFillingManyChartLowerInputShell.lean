import BoseEinstein.ExchangeFillingManyChartInputRegionNumber

/-! The lower number gap in the original independent physical and auxiliary shell populations. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable section

open private nativeCountMass_eq_ofReal_integral from BoseEinstein.ExchangeFillingNativeManyChartLowerRealCount
open private measurable_lowerPhysicalChartFeature from BoseEinstein.ExchangeFillingNativeManyChartLowerRealCount
open private measurable_lowerShellFeature from BoseEinstein.ExchangeFillingNativeManyChartLowerShell

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The physical part of the original lower shell in one chart. -/
def lowerPhysicalShellRegion (H K : ℝ) (c : C) : Set (Torus L) :=
  localExchangeCell L (F.physicalOrigin c) H ∩
    (localExchangeLift L (F.physicalOrigin c) ⁻¹' localExchangeInset H (3 * K))ᶜ

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The auxiliary part of the lower shell includes the exterior of the rotation plateau. -/
def lowerAuxiliaryShellRegion (H K : ℝ) (c : C) : Set (Torus M) :=
  (localExchangeLift M (F.auxiliaryOrigin c) ⁻¹' localExchangeInset H (3 * K))ᶜ

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem measurableSet_lowerPhysicalShellRegion (H K : ℝ) (c : C) : MeasurableSet (F.lowerPhysicalShellRegion H K c) :=
  (measurableSet_localExchangeCell L (F.physicalOrigin c) H).inter
    (((measurePreserving_localExchangeLift L (F.physicalOrigin c)).measurable
      (measurableSet_localExchangeInset H (3 * K))).compl)

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem measurableSet_lowerAuxiliaryShellRegion (H K : ℝ) (c : C) : MeasurableSet (F.lowerAuxiliaryShellRegion H K c) :=
  ((measurePreserving_localExchangeLift M (F.auxiliaryOrigin c)).measurable
    (measurableSet_localExchangeInset H (3 * K))).compl

variable (k : Option C → ℕ) {N : ℕ}
local notation "X" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : Fin N ↦ inputVolume C L M)
local notation "B" => inputSpeciesBox L M k

set_option backward.isDefEq.respectTransparency false in
/-- The original physical chart count on the native Gibbs product is the physical factor alone. -/
theorem nativeCountMass_symmetricProduct_lowerPhysicalChart_eq (E : (Σ s, Fin (k s)) ≃ Fin N)
    (u : ∀ s, Jet (B s)) (hBos : ∀ s, IsBosonic (B s) (u s).1) (hNorm : ∀ s, ‖(u s).1‖ = 1)
    (H : ℝ) (c : C) :
    nativeCountMass ν (symmetricProductInputRepresentative L M k E u) (F.lowerPhysicalChartFeature H c) =
      ∫⁻ x : Configuration (B none), localExchangePositionCount (localExchangeCell L (F.physicalOrigin c) H) ⟨k none, x⟩
        ∂inputJetPositionLaw L M k none (u none) := by
  let A (s : Option C) : Set (Torus (inputSpeciesSide L M s)) := match s with
    | none => localExchangeCell L (F.physicalOrigin c) H
    | some _ => ∅
  have hA (s : Option C) : MeasurableSet (A s) := by cases s <;> simp [A, measurableSet_localExchangeCell]
  have hFeature : F.lowerPhysicalChartFeature H c = inputRegionFeature L M A := by
    funext z
    cases z <;> simp [lowerPhysicalChartFeature, inputRegionFeature, A]
  rw [hFeature, nativeCountMass_symmetricProduct_inputRegion_eq L M k E u hBos hNorm A hA, Fintype.sum_option]
  simp [A, localExchangePositionCount]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The lower shell count contains exactly one physical and one auxiliary factor count. -/
theorem nativeCountMass_symmetricProduct_lowerShell_eq (E : (Σ s, Fin (k s)) ≃ Fin N)
    (u : ∀ s, Jet (B s)) (hBos : ∀ s, IsBosonic (B s) (u s).1) (hNorm : ∀ s, ‖(u s).1‖ = 1)
    (H K : ℝ) (c : C) :
    nativeCountMass ν (symmetricProductInputRepresentative L M k E u) (F.lowerShellFeature H K c) =
      (∫⁻ x : Configuration (B none), localExchangePositionCount (F.lowerPhysicalShellRegion H K c) ⟨k none, x⟩
        ∂inputJetPositionLaw L M k none (u none)) +
       ∫⁻ x : Configuration (B (some c)), localExchangePositionCount (F.lowerAuxiliaryShellRegion H K c) ⟨k (some c), x⟩
        ∂inputJetPositionLaw L M k (some c) (u (some c)) := by
  let A (s : Option C) : Set (Torus (inputSpeciesSide L M s)) := match s with
    | none => F.lowerPhysicalShellRegion H K c
    | some d => if d = c then F.lowerAuxiliaryShellRegion H K c else ∅
  have hA (s : Option C) : MeasurableSet (A s) := by
    cases s with
    | none => exact F.measurableSet_lowerPhysicalShellRegion H K c
    | some d => by_cases hd : d = c <;> simp [A, hd, F.measurableSet_lowerAuxiliaryShellRegion]
  have hFeature : F.lowerShellFeature H K c = inputRegionFeature L M A := by
    funext z
    rcases z with x | ⟨d, x⟩
    · simp [lowerShellFeature, inputRegionFeature, A, lowerPhysicalShellRegion]
    · by_cases hd : d = c <;> simp [lowerShellFeature, inputRegionFeature, A, hd, lowerAuxiliaryShellRegion]
  rw [hFeature, nativeCountMass_symmetricProduct_inputRegion_eq L M k E u hBos hNorm A hA, Fintype.sum_option,
    Finset.sum_eq_single c]
  · simp only [A, ite_eq_left rfl]
  · intro d _ hd
    simp [A, hd, localExchangePositionCount]
  · simp

variable {m : ℕ}
local notation "ι" => Fin (m + 1)
local notation "η" => Measure.pi (fun _ : ι ↦ inputVolume C L M)
local notation "S" => Option (C × Bool)
local instance lowerInputShellOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1550000 in
/-- The actual grouped lower live-arm population has a two-direction bound by
the true physical chart and shell populations of the normalized independent input. -/
theorem lowerProduct_occupation_liveNumberGap_le_inputShell (E : (Σ s, Fin (k s)) ≃ ι)
    (u : ∀ s, Jet (B s)) (hBos : ∀ s, IsBosonic (B s) (u s).1) (hNorm : ∀ s, ‖(u s).1‖ = 1)
    {H K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K) (r : ℝ) (c : C) :
    let V := (symmetricProductJetAt L M k E u).1
    let U := symmetricProductInputRepresentative L M k E u
    let W := F.lowerOccupations H K r V U (measurable_symmetricProductInputRepresentative L M k E u)
      (symmetricProductInputRepresentative_ae L M k E u) (symmetricProductInputRepresentative_symmetric L M k E u)
    let A := ∑ q : ExchangeOccupations S (Fintype.card ι), (q.val (some (c, false)) : ℝ≥0∞) * ENNReal.ofReal (‖W q‖ ^ 2)
    let Bc := ∫⁻ x : Configuration (B none), localExchangePositionCount (localExchangeCell L (F.physicalOrigin c) H) ⟨k none, x⟩
      ∂inputJetPositionLaw L M k none (u none)
    let J := (∫⁻ x : Configuration (B none), localExchangePositionCount (F.lowerPhysicalShellRegion H K c) ⟨k none, x⟩
        ∂inputJetPositionLaw L M k none (u none)) +
       ∫⁻ x : Configuration (B (some c)), localExchangePositionCount (F.lowerAuxiliaryShellRegion H K c) ⟨k (some c), x⟩
        ∂inputJetPositionLaw L M k (some c) (u (some c))
    A ≤ Bc + J ∧ Bc ≤ A + J := by
  intro V U W A Bc J
  have hMeas := measurable_symmetricProductInputRepresentative L M k E u
  have hRep := symmetricProductInputRepresentative_ae L M k E u
  have hLp : MemLp U 2 η := (Lp.memLp V).ae_eq hRep
  let a := ∑ q : ExchangeOccupations S (Fintype.card ι), (q.val (some (c, false)) : ℝ) * ‖W q‖ ^ 2
  let b := ∫ z, ((∑ i, F.lowerPhysicalChartFeature H c (z i) : ℕ) : ℝ) * ‖U z‖ ^ 2 ∂η
  let j := ∫ z, ((∑ i, F.lowerShellFeature H K c (z i) : ℕ) : ℝ) * ‖U z‖ ^ 2 ∂η
  have ha₀ : 0 ≤ a := Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hb₀ : 0 ≤ b := integral_nonneg (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hj₀ : 0 ≤ j := integral_nonneg (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hA : A = ENNReal.ofReal a := by
    unfold a
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
    exact Finset.sum_congr rfl (fun _ _ ↦ by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast])
  have hB₀ (x : X) : F.lowerPhysicalChartFeature H c x ≤ 1 := by
    cases x with
    | inl y => simp only [lowerPhysicalChartFeature]; split <;> decide
    | inr y => simp [lowerPhysicalChartFeature]
  have hJ₀ (x : X) : F.lowerShellFeature H K c x ≤ 1 := by
    rcases x with y | ⟨d, y⟩ <;> simp only [lowerShellFeature] <;> split <;> decide
  have hB : Bc = ENNReal.ofReal b :=
    (F.nativeCountMass_symmetricProduct_lowerPhysicalChart_eq k E u hBos hNorm H c).symm.trans
      (nativeCountMass_eq_ofReal_integral hLp _ (measurable_lowerPhysicalChartFeature F H c) hB₀)
  have hJ : J = ENNReal.ofReal j :=
    (F.nativeCountMass_symmetricProduct_lowerShell_eq k E u hBos hNorm H K c).symm.trans
      (nativeCountMass_eq_ofReal_integral hLp _ (measurable_lowerShellFeature F H K c) hJ₀)
  have hGap : |a - b| ≤ j := F.canonicalLower_occupations_liveNumberGap_le_shell hK hF r c V U hMeas hRep
    (symmetricProductInputRepresentative_symmetric L M k E u)
  rw [hA, hB, hJ, ← ENNReal.ofReal_add hb₀ hj₀, ← ENNReal.ofReal_add ha₀ hj₀]
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith only [(abs_le.mp hGap).2]),
    ENNReal.ofReal_le_ofReal (by linarith only [(abs_le.mp hGap).1])⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
