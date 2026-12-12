import BoseEinstein.ExchangeFillingManyChartInputGridCount
import BoseEinstein.ExchangeFillingNativeManyChartSymmetricPosition

/-! Exact physical multiple counts in the normalized bosonic many-chart Gibbs product. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set GoodSiteRouting
open scoped Classical ENNReal BigOperators

open private measurePreserving_inputLabelReindex from BoseEinstein.ExchangeFillingNativeManyChartGibbsCore
open private sum_indicator_eq_card_localCellLabels from BoseEinstein.ExchangeFillingNativeManyChartPlateauCount

noncomputable section

variable {C : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable (L M : SideLength) (k : Option C → ℕ) {N : ℕ}

local notation "X" => ExchangeFillingManyChartInputPoint C L M
local notation "Labels" => Σ s, Fin (k s)
local notation "Config" => InputSpeciesConfigurations L M k
local notation "B" => inputSpeciesBox L M k
local notation "μ" => Measure.pi (fun _ : Fin N ↦ inputVolume C L M)
local notation "η" => Measure.pi (fun _ : Labels ↦ inputVolume C L M)

/-- The definite measurable, pointwise bosonic representative of the true form jet. -/
def symmetricProductInputRepresentative (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s)) : (Fin N → X) → ℂ :=
  symmetrizeInputValue (orderedInputAssignment k E) (orderedProductInputRep L M k E u)

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem symmetricProductInputRepresentative_symmetric (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s))
    (σ : Equiv.Perm (Fin N)) (x : Fin N → X) :
    symmetricProductInputRepresentative L M k E u (x ∘ σ) = symmetricProductInputRepresentative L M k E u x :=
  symmetrizeInputValue_symmetric _ _ σ x

theorem symmetricProductInputRepresentative_ae (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s)) :
    (symmetricProductJetAt L M k E u).1 =ᵐ[μ] symmetricProductInputRepresentative L M k E u :=
  symmetrizeInput_ae _ _ _ (orderedProductJetAt_ae_inputRep L M k E u)

private theorem measurable_orderedProductInputRep (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s)) :
    Measurable (orderedProductInputRep L M k E u) := by
  have hMeas : Measurable (fun x : Config ↦ ∏ s, (u s).1 (x s)) :=
    Finset.measurable_prod _ fun s _ ↦ (Lp.stronglyMeasurable (u s).1).measurable.comp (measurable_pi_apply s)
  have hX := (hMeas.comp (measurePreserving_projectInputSpecies L M k).measurable).indicator
    (measurableSet_inputSpeciesBranch L M k)
  exact hX.comp (measurePreserving_inputLabelReindex L M k E).measurable

theorem measurable_symmetricProductInputRepresentative (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s)) :
    Measurable (symmetricProductInputRepresentative L M k E u) :=
  measurable_symmetrizeInputValue _ (measurable_orderedProductInputRep L M k E u)

private theorem localMultipleCount_equiv {A D Y : Type*} [Fintype A] [Fintype D]
    (e : A ≃ D) (Q : Set Y) (z : D → Y) : localMultipleCount Q (z ∘ e) = localMultipleCount Q z := by
  simp only [localMultipleCount, ← sum_indicator_eq_card_localCellLabels]
  rw [show (∑ i, if (z ∘ e) i ∈ Q then (1 : ℕ) else 0) = ∑ i, if z i ∈ Q then 1 else 0 from
    Equiv.sum_comp e (fun i ↦ if z i ∈ Q then (1 : ℕ) else 0)]

set_option maxHeartbeats 1800000 in
/-- The exact physical multiple-count expectation of the actual normalized
bosonic input reduces to the physical factor and the independent auxiliary norms. -/
theorem integral_symmetricProductInput_physicalGridCount
    (E : Labels ≃ Fin N) (u : ∀ s, Jet (B s)) (hu : ∀ s, IsBosonic (B s) (u s).1)
    {p : ℕ} (cells : Finset (Child p)) :
    (∫ z, (∑ i ∈ cells, (localMultipleCount (inputPhysicalRegion (torusMeshCell L i)) z : ℝ)) *
        ‖symmetricProductInputRepresentative L M k E u z‖ ^ 2 ∂μ) =
      (∫ x, (∑ i ∈ cells, (localMultipleCount (torusMeshCell L i) x : ℝ)) * ‖(u none).1 x‖ ^ 2) *
        ∏ c : C, ‖(u (some c)).1‖ ^ 2 := by
  let G (z : Fin N → X) : ℝ := ∑ i ∈ cells, (localMultipleCount (inputPhysicalRegion (torusMeshCell L i)) z : ℝ)
  let g (z : Labels → X) : ℝ := ∑ i ∈ cells, (localMultipleCount (inputPhysicalRegion (torusMeshCell L i)) z : ℝ)
  let U := extendInputSpecies L M k (fun x : Config ↦ ∏ s, (u s).1 (x s))
  have hG : Measurable G := Finset.measurable_fun_sum _ (fun i _ ↦ measurable_localMultipleCount_real
    (measurableSet_sum_iff.mpr ⟨measurableSet_torusMeshCell L i, MeasurableSet.empty⟩))
  have h₀ (z : Fin N → X) : 0 ≤ G z := Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  have hB (z : Fin N → X) : G z ≤ (cells.card : ℝ) * Fintype.card (Fin N) := by
    calc
      _ ≤ ∑ _ ∈ cells, (Fintype.card (Fin N) : ℝ) := Finset.sum_le_sum (fun i _ ↦ Nat.cast_le.mpr
        (localMultipleCount_le_labels (inputPhysicalRegion (torusMeshCell L i)) z))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hBound : MemLp (fun z ↦ (G z : ℂ)) ∞ μ := MemLp.of_bound
    (Complex.continuous_ofReal.measurable.comp hG).aestronglyMeasurable _
    (Eventually.of_forall fun z ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (h₀ z)]; exact hB z)
  have hSym : ∀ (σ : Equiv.Perm (Fin N)) z, G (z ∘ σ) = G z := fun σ z ↦
    Finset.sum_congr rfl (fun i _ ↦ congrArg (fun n : ℕ ↦ (n : ℝ))
      (localMultipleCount_equiv σ (inputPhysicalRegion (torusMeshCell L i)) z))
  have hComp (z : Fin N → X) : g (z ∘ E) = G z :=
    Finset.sum_congr rfl (fun i _ ↦ congrArg (fun n : ℕ ↦ (n : ℝ))
      (localMultipleCount_equiv E (inputPhysicalRegion (torusMeshCell L i)) z))
  have hU : Measurable U := by
    have h : Measurable (fun x : Config ↦ ∏ s, (u s).1 (x s)) :=
      Finset.measurable_prod _ fun s _ ↦ (Lp.stronglyMeasurable (u s).1).measurable.comp (measurable_pi_apply s)
    exact (h.comp (measurePreserving_projectInputSpecies L M k).measurable).indicator (measurableSet_inputSpeciesBranch L M k)
  have hg : Measurable g := by
    let : LinearOrder Labels := LinearOrder.lift' (Fintype.equivFin Labels) (Equiv.injective _)
    exact Finset.measurable_fun_sum _ (fun i _ ↦ measurable_localMultipleCount_real
      (measurableSet_sum_iff.mpr ⟨measurableSet_torusMeshCell L i, MeasurableSet.empty⟩))
  have hE := measurePreserving_inputLabelReindex L M k E
  calc
    _ = ∫ z, G z * ‖(symmetricProductJetAt L M k E u).1 z‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      exact (symmetricProductInputRepresentative_ae L M k E u).mono
        (fun z h ↦ congrArg (fun w : ℂ ↦ G z * ‖w‖ ^ 2) h.symm)
    _ = ∫ z, G z * ‖orderedProductInputRep L M k E u z‖ ^ 2 ∂μ :=
      integral_symmetricProductJetAt_weightedPosition_eq L M k E u hu G hBound hSym
    _ = ∫ z, g z * ‖U z‖ ^ 2 ∂η := by
      simp_rw [← hComp, orderedProductInputRep]
      exact (integral_map hE.measurable.aemeasurable (hg.mul (hU.norm.pow_const 2)).aestronglyMeasurable).symm.trans
        (congrArg (fun η' : Measure (Labels → X) ↦ ∫ z, g z * ‖U z‖ ^ 2 ∂η') hE.map_eq)
    _ = _ := integral_orderedProductInput_physicalGridCount L M k cells (fun s ↦ (u s).1)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
