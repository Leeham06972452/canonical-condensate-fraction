import BoseEinstein.ExchangeFillingNativeIdealDiscard
import BoseEinstein.ExchangeFillingNativeManyChartUpperGradientBound
import BoseEinstein.ExchangeFillingNativeManyChartOccupationDiscard

/-! The discarded population at the simultaneous upper screen is paid by chart-local collisions. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private manyChartScreenAngle_embed_auxiliary from BoseEinstein.ExchangeFillingNativeManyChartGradientSplit
open private measurePreserving_physicalChart_eval from BoseEinstein.ExchangeFillingNativeManyChartGradientLaw
open private exchangeFillingNativeCrossTorus_activeUpperRegion
  from BoseEinstein.ExchangeFillingNativeScreenGradient

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (k : Option C → ℕ) {m : ℕ}

local notation "Label" => Fin (m + 1)
local notation "X" => ExchangeFillingManyChartInputPoint C L M
local notation "B" => inputSpeciesBox L M k
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)
local notation:max "ζ" K:arg => (canonicalExchangeInsetCutoff (5 * K) (K / 8) (K / 4))

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem sum_upperScreenLoss_embed (K r : ℝ) (E : (Σ s, Fin (k s)) ≃ Label) (z : (∀ s : Option C, Configuration (B s))) :
    (∑ a : Label, Real.sin (F.upperScreenAngle K r a (embedInputSpeciesAt L M k E z)) ^ 2) =
      ∑ c, exchangeFillingNativeIdealScreenLoss (F.physicalOrigin c) (F.auxiliaryOrigin c) r (ζ K)
        ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩ := by
  let g (a : Label) := Real.sin (F.upperScreenAngle K r a (embedInputSpeciesAt L M k E z)) ^ 2
  change (∑ a, g a) = _
  rw [← Equiv.sum_comp E g, Fintype.sum_sigma, Fintype.sum_option]
  have hZero (i : Fin (k none)) : g (E ⟨none, i⟩) = 0 := by
    have hPoint : embedInputSpeciesAt L M k E z (E ⟨none, i⟩) = Sum.inl (z none i) :=
      embedInputSpeciesAt_apply (L := L) (M := M) k E z ⟨none, i⟩
    simp [g, upperScreenAngle, hPoint]
  simp only [hZero, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [F.upperScreenAngle_eq_manyChartScreenAngle,
    manyChartScreenAngle_embed_auxiliary F k E (fun _ ↦ ζ K) r true z c i]
  rfl

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem upperScreenLoss_le_chartCollision (c : C) {K r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hSmall : 3 * r ≤ K / 16) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val)
    (z : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M)) :
    ENNReal.ofReal (exchangeFillingNativeIdealScreenLoss (F.physicalOrigin c) (F.auxiliaryOrigin c) r (ζ K) z.1 z.2) ≤
      F.upperScreenCollision K r c z := by
  let W := exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K
  let V := exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) K
  have hSupp : Function.support (ζ K) ⊆ localExchangeInset (5 * K) (K / 8) :=
    support_canonicalExchangeInsetCutoff_subset (by linarith)
  have hInactive (x y) (hx : x ∉ W) :
      exchangeFillingCrossTorusPairTest L M (F.physicalOrigin c) (F.auxiliaryOrigin c) r (ζ K) x y = 0 := by
    by_contra h
    exact hx (exchangeFillingNativeCrossTorus_activeUpperRegion (F.physicalOrigin c) (F.auxiliaryOrigin c) hL hK hr hSmall h)
  have hZone (y) (hy : y ∉ V) : localExchangeAngle M (F.auxiliaryOrigin c) (ζ K) y = 0 := by
    by_contra h
    have hz := hSupp h
    apply hy
    intro j _
    obtain ⟨hLo, hHi⟩ := hz j (mem_univ j)
    exact ⟨by linarith, by linarith⟩
  exact exchangeFillingNativeIdealScreenLoss_le (F.physicalOrigin c) (F.auxiliaryOrigin c)
    hL hM hr (by linarith : 3 * r < K / 8) hSupp W V hInactive hZone z.1 z.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The upper discard probability on the original true symmetric wave is
bounded by the chart-local mixed and auxiliary collision expectations. -/
theorem lintegral_symmetricProduct_upperScreenLoss_le_collision {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hSmall : 3 * r ≤ K / 16)
    (E : (Σ s, Fin (k s)) ≃ Label) (u : ∀ s, Jet (B s))
    (hBos : ∀ s, IsBosonic (B s) (u s).1) (hNorm : ∀ s, ‖(u s).1‖ = 1) :
    (∫⁻ x, ENNReal.ofReal (∑ a : Label, Real.sin (F.upperScreenAngle K r a x) ^ 2) *
      ENNReal.ofReal (‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2) ∂ν) ≤
      ∑ c, ∫⁻ xy : Configuration (B none) × Configuration (B (some c)),
        F.upperScreenCollision K r c (⟨k none, xy.1⟩, ⟨k (some c), xy.2⟩)
        ∂((inputJetPositionLaw L M k none (u none)).prod (inputJetPositionLaw L M k (some c) (u (some c)))) := by
  let P (s : Option C) := inputJetPositionLaw L M k s (u s)
  let (s : Option C) : IsProbabilityMeasure (P s) := isProbabilityMeasure_inputJetPositionLaw L M k s (u s) (hNorm s)
  let w (s : Option C) (z : Configuration (B s)) := ENNReal.ofReal (‖(u s).1 z‖ ^ 2)
  let V (s : Option C) : Measure (Configuration (B s)) := volume
  have hw (s : Option C) : Measurable (w s) := ((Lp.stronglyMeasurable (u s).1).measurable.norm.pow_const 2).ennreal_ofReal
  let (s : Option C) : SigmaFinite ((V s).withDensity (w s)) := inferInstanceAs (SigmaFinite (P s))
  have hLaw : (Measure.pi V).withDensity (fun z ↦ ∏ s, w s (z s)) = Measure.pi P :=
    MarkedSegment.withDensity_depPi_prod V w hw
  let G (c : C) (xy : Configuration (B none) × Configuration (B (some c))) :=
    F.upperScreenCollision K r c (⟨k none, xy.1⟩, ⟨k (some c), xy.2⟩)
  have hL (c : C) : 5 * K ≤ L.val := hF.1 c ▸ F.physicalFits c
  have hM (c : C) : 5 * K ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  have hG (c : C) : Measurable (G c) := (F.measurable_upperScreenCollision hK c (hL c) (hM c)).comp
    (((measurable_coherentPosition_mk (k none)).comp measurable_fst).prodMk
      ((measurable_coherentPosition_mk (k (some c))).comp measurable_snd))
  let g (x : Label → X) := ∑ a : Label, Real.sin (F.upperScreenAngle K r a x) ^ 2
  have hg : Measurable g := Finset.measurable_fun_sum _ (fun a _ ↦
    (Real.continuous_sin.measurable.comp (F.measurable_upperScreenAngle K r a)).pow_const 2)
  have hg₀ (x : Label → X) : 0 ≤ g x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hB (x : Label → X) : g x ≤ (m + 1 : ℕ) := by
    calc
      _ ≤ ∑ _ : Label, (1 : ℝ) := Finset.sum_le_sum (fun _ _ ↦ Real.sin_sq_le_one _)
      _ = _ := by simp
  have hSym (p : Equiv.Perm Label) (x : Label → X) : g (x ∘ p) = g x := by
    unfold g
    simp_rw [F.upperScreenAngle_relabel K r p x]
    exact Equiv.sum_comp p (fun a ↦ Real.sin (F.upperScreenAngle K r a x) ^ 2)
  have hEach (c : C) : Measurable (fun z : (∀ s : Option C, Configuration (B s)) ↦ G c (z none, z (some c))) :=
    (hG c).comp ((measurable_pi_apply none).prodMk (measurable_pi_apply (some c)))
  let H (z : (∀ s : Option C, Configuration (B s))) := ∑ c, G c (z none, z (some c))
  have hH : Measurable H := Finset.measurable_fun_sum _ (fun c _ ↦ hEach c)
  have hDensity : Measurable (fun z : (∀ s : Option C, Configuration (B s)) ↦ ∏ s, w s (z s)) :=
    Finset.measurable_prod _ (fun s _ ↦ (hw s).comp (measurable_pi_apply s))
  change (∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal (‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2) ∂ν) ≤ _
  rw [lintegral_symmetricProductJetAt_weightedPosition_embed L M k E u hBos g hg hg₀ _ hB hSym]
  calc
    _ ≤ ∫⁻ z : (∀ s : Option C, Configuration (B s)), H z * (∏ s, w s (z s)) ∂Measure.pi V := by
      apply lintegral_mono
      intro z
      apply mul_le_mul_of_nonneg_right _ zero_le
      rw [show g (embedInputSpeciesAt L M k E z) = _ from F.sum_upperScreenLoss_embed k K r E z]
      have hNonneg (c : C) : 0 ≤ exchangeFillingNativeIdealScreenLoss (F.physicalOrigin c)
          (F.auxiliaryOrigin c) r (ζ K) ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩ :=
        Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
      exact (ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ hNonneg c)).le.trans
        (Finset.sum_le_sum (fun c _ ↦ F.upperScreenLoss_le_chartCollision c hK hr hSmall (hL c) (hM c)
          (⟨k none, z none⟩, ⟨k (some c), z (some c)⟩)))
    _ = ∫⁻ z, H z ∂Measure.pi P := by
      rw [← hLaw, lintegral_withDensity_eq_lintegral_mul (Measure.pi V) hDensity hH]
      exact lintegral_congr (fun _ ↦ mul_comm _ _)
    _ = _ := by
      unfold H
      rw [lintegral_finsetSum _ (fun c _ ↦ hEach c)]
      exact Finset.sum_congr rfl (fun c _ ↦ (measurePreserving_physicalChart_eval L M k P c).lintegral_comp (hG c))

end
end ExchangeFillingNativeChartFamily
end BoseEinstein




