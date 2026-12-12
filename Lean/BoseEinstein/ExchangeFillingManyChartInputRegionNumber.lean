import BoseEinstein.ExchangeFillingNativeManyChartGradientLaw
import BoseEinstein.ExchangeFillingNativeManyChartLowerOccupationNumber

/-! Exact regional populations in the independent bosonic native input. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped Classical ENNReal BigOperators
noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable (L M : SideLength) (k : Option C → ℕ) {N : ℕ}

local notation "X" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : Fin N ↦ inputVolume C L M)
local notation "B" => inputSpeciesBox L M k
local notation "Conf" => InputSpeciesConfigurations L M k
private abbrev InputSpatialRegions (L M : SideLength) (C : Type*) :=
  ∀ s : Option C, Set (Torus (inputSpeciesSide L M s))
local notation "Regions" => InputSpatialRegions L M C

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- Select a spatial region on every actual input species. -/
def inputRegionFeature (A : Regions) : X → ℕ
  | .inl x => if x ∈ A none then 1 else 0
  | .inr (c, x) => if x ∈ A (some c) then 1 else 0

omit [DecidableEq C] in
theorem measurable_inputRegionFeature (A : Regions) (hA : ∀ s, MeasurableSet (A s)) :
    Measurable (inputRegionFeature L M A) := by
  apply Measurable.sumElim
  · exact Measurable.ite (hA none) measurable_const measurable_const
  · have hSet : MeasurableSet {q : C × Torus M | q.2 ∈ A (some q.1)} := by
      have hEq : {q : C × Torus M | q.2 ∈ A (some q.1)} = ⋃ c : C, ({c} ×ˢ A (some c)) := by
        ext ⟨d, x⟩
        change x ∈ A (some d) ↔ (d, x) ∈ ⋃ c : C, ({c} ×ˢ A (some c))
        constructor
        · intro h
          apply Set.mem_iUnion.mpr
          exact ⟨d, Set.mem_prod.mpr ⟨Set.mem_singleton d, h⟩⟩
        · intro h
          obtain ⟨c, hc⟩ := Set.mem_iUnion.mp h
          obtain ⟨hd, hx⟩ := Set.mem_prod.mp hc
          have he : d = c := Set.mem_singleton_iff.mp hd
          subst c
          exact hx
      rw [hEq]
      exact MeasurableSet.iUnion fun c ↦ (measurableSet_singleton c).prod (hA (some c))
    exact Measurable.ite hSet measurable_const measurable_const

private theorem lintegral_sum_productDensity {T : Type*} [Fintype T] {Y : T → Type*}
    [∀ s, MeasurableSpace (Y s)] (V : ∀ s, Measure (Y s)) [∀ s, IsFiniteMeasure (V s)]
    (w g : ∀ s, Y s → ℝ≥0∞) (hw : ∀ s, Measurable (w s)) (hg : ∀ s, Measurable (g s))
    [∀ s, IsProbabilityMeasure ((V s).withDensity (w s))] :
    (∫⁻ z, (∑ s, g s (z s)) * (∏ s, w s (z s)) ∂(Measure.pi V)) =
      ∑ s, ∫⁻ z, g s z ∂((V s).withDensity (w s)) := by
  let P (s : T) := (V s).withDensity (w s)
  let J (z : ∀ s, Y s) := ∑ s, g s (z s)
  let D (z : ∀ s, Y s) := ∏ s, w s (z s)
  have hEach (s : T) : Measurable (fun z : ∀ s, Y s ↦ g s (z s)) := (hg s).comp (measurable_pi_apply s)
  have hJ : Measurable J := Finset.measurable_fun_sum _ (fun s _ ↦ hEach s)
  have hD : Measurable D := Finset.measurable_prod _ (fun s _ ↦ (hw s).comp (measurable_pi_apply s))
  have hLaw : (Measure.pi V).withDensity D = Measure.pi P := MarkedSegment.withDensity_depPi_prod V w hw
  calc
    _ = ∫⁻ z, D z * J z ∂(Measure.pi V) := lintegral_congr (fun z ↦ mul_comm _ _)
    _ = ∫⁻ z, J z ∂((Measure.pi V).withDensity D) := (lintegral_withDensity_eq_lintegral_mul (Measure.pi V) hD hJ).symm
    _ = ∫⁻ z, J z ∂(Measure.pi P) := congrArg (fun μ ↦ ∫⁻ z, J z ∂μ) hLaw
    _ = _ := by
      unfold J
      rw [lintegral_finsetSum _ (fun s _ ↦ hEach s)]
      exact Finset.sum_congr rfl (fun s _ ↦ (measurePreserving_eval P s).lintegral_comp (hg s))

set_option maxHeartbeats 350000 in
/-- A regional count on the native symmetrized input is the sum of the original
normalized species-factor counts, with all independent spectators integrated out. -/
theorem nativeCountMass_symmetricProduct_inputRegion_eq (E : (Σ s, Fin (k s)) ≃ Fin N)
    (u : ∀ s, Jet (B s)) (hBos : ∀ s, IsBosonic (B s) (u s).1) (hNorm : ∀ s, ‖(u s).1‖ = 1)
    (A : Regions) (hA : ∀ s, MeasurableSet (A s)) :
    nativeCountMass ν (symmetricProductInputRepresentative L M k E u) (inputRegionFeature L M A) =
      ∑ s, ∫⁻ x : Configuration (B s), localExchangePositionCount (A s) ⟨k s, x⟩
        ∂inputJetPositionLaw L M k s (u s) := by
  let G (z : Fin N → X) := ∑ i, (inputRegionFeature L M A (z i) : ℝ)
  let g (s : Option C) (x : Configuration (B s)) : ℝ≥0∞ := localExchangePositionCount (A s) ⟨k s, x⟩
  have hG : Measurable G := Finset.measurable_sum _ (fun i _ ↦
    (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).comp
      ((measurable_inputRegionFeature L M A hA).comp (measurable_pi_apply i)))
  have hg (s : Option C) : Measurable (g s) := (measurable_localExchangePositionCount (hA s)).comp
    (measurable_coherentPosition_mk (k s))
  have hG₀ (z : Fin N → X) : 0 ≤ G z := Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  have hGB (z : Fin N → X) : G z ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ ↦ by
        rcases z i with x | ⟨c, x⟩ <;> simp [inputRegionFeature] <;> split <;> norm_num)
      _ = _ := by simp
  have hInv (σ : Equiv.Perm (Fin N)) (z : Fin N → X) : G (z ∘ σ) = G z :=
    Equiv.sum_comp σ (fun i ↦ (inputRegionFeature L M A (z i) : ℝ))
  have hEmbed (z : Conf) : ENNReal.ofReal (G (embedInputSpeciesAt L M k E z)) = ∑ s, g s (z s) := by
    unfold G
    rw [← Equiv.sum_comp E, Fintype.sum_sigma]
    simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _), ENNReal.ofReal_natCast, embedInputSpeciesAt_apply]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro i _
    cases s <;> by_cases h : z _ i ∈ A _ <;> simp [inputRegionFeature, insertSpecies, h] <;> assumption
  let w (s : Option C) (x : Configuration (B s)) := ENNReal.ofReal (‖(u s).1 x‖ ^ 2)
  let V (s : Option C) : Measure (Configuration (B s)) := volume
  let (s : Option C) : IsProbabilityMeasure ((V s).withDensity (w s)) :=
    isProbabilityMeasure_inputJetPositionLaw L M k s (u s) (hNorm s)
  have hw (s : Option C) : Measurable (w s) := ((Lp.stronglyMeasurable (u s).1).measurable.norm.pow_const 2).ennreal_ofReal
  let U := symmetricProductInputRepresentative L M k E u
  let W : Lp ℂ 2 ν := (symmetricProductJetAt L M k E u).1
  let J (z : Fin N → X) : ℝ≥0∞ := ∑ a, (inputRegionFeature L M A (z a) : ℝ≥0∞)
  have hRep : U =ᵐ[ν] ⇑W := (symmetricProductInputRepresentative_ae L M k E u).symm
  have hRead : (fun z ↦ ENNReal.ofReal (‖U z‖ ^ 2) * J z) =ᵐ[ν]
      (fun z ↦ ENNReal.ofReal (‖W z‖ ^ 2) * J z) :=
    hRep.mono fun z hz ↦ congrArg (fun a : ℂ ↦ ENNReal.ofReal (‖a‖ ^ 2) * J z) hz
  have hCount (z : Fin N → X) : ENNReal.ofReal (G z) = J z := by
    simp only [G, J, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  change (∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) * J z ∂ν) = _
  calc
    _ = ∫⁻ z, ENNReal.ofReal (‖W z‖ ^ 2) * J z ∂ν := lintegral_congr_ae hRead
    _ = ∫⁻ z, ENNReal.ofReal (G z) * ENNReal.ofReal (‖W z‖ ^ 2) ∂ν :=
      lintegral_congr (fun z ↦ (mul_comm _ _).trans (congrArg (· * _) (hCount z).symm))
    _ = ∫⁻ z : Conf, (∑ s, g s (z s)) * (∏ s, w s (z s)) ∂inputSpeciesConfigurationVolume L M k := by
      exact (lintegral_symmetricProductJetAt_weightedPosition_embed L M k E u hBos G hG hG₀ (N : ℝ) hGB hInv).trans
        (lintegral_congr (fun z ↦ congrArg (· * _) (hEmbed z)))
    _ = _ := lintegral_sum_productDensity V w g hw hg

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
