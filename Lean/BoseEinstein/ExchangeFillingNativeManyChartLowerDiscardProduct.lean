import BoseEinstein.ExchangeFillingNativeScreenCount
import BoseEinstein.ExchangeFillingNativeManyChartLowerGradientBound
import BoseEinstein.ExchangeFillingNativeManyChartOccupationDiscard
import BoseEinstein.ExchangeFillingNativeManyChartLowerOccupations

/-! The discarded population at the simultaneous lower screen is paid by chart-local mixed collisions. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private manyChartScreenAngle_embed_auxiliary from BoseEinstein.ExchangeFillingNativeManyChartGradientSplit
open private measurePreserving_physicalChart_eval from BoseEinstein.ExchangeFillingNativeManyChartGradientLaw
open private chartConfig from BoseEinstein.ExchangeFillingNativeManyChartGradientSplit

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (k : Option C → ℕ) {N : ℕ}

local notation "Label" => Fin N
local notation "X" => ExchangeFillingManyChartInputPoint C L M
local notation "B" => inputSpeciesBox L M k
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)
local notation:max "ζ" H:arg K:arg => (canonicalExchangeLowerScreen H K)

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private def nativeLowerChartScreenLoss (H K r : ℝ) (c : C)
    (xs : CoherentPositionConfiguration (Torus L)) (ys : CoherentPositionConfiguration (Torus M)) : ℝ :=
  ∑ a : Fin ys.1, Real.sin (exchangeFillingNativeCrossScreenAngle (F.physicalOrigin c) (F.auxiliaryOrigin c)
    r (ζ H K) xs (ys.2 a)) ^ 2

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem lowerNativeScreenAngle_eq_cross (H K r : ℝ) (c : C)
    (xs : CoherentPositionConfiguration (Torus L)) (ys : CoherentPositionConfiguration (Torus M)) (a : Fin ys.1) :
    exchangeFillingNativeScreenAngle (F.physicalOrigin c) (F.auxiliaryOrigin c) (ζ H K) r false
      (.inr a) (exchangeFillingNativeLabelInput xs ys) =
    exchangeFillingNativeCrossScreenAngle (F.physicalOrigin c) (F.auxiliaryOrigin c) r (ζ H K) xs (ys.2 a) := by
  unfold exchangeFillingNativeScreenAngle exchangeFillingNativeCrossScreenAngle exchangeScreenAngle
  simp only [exchangeFillingNativeLabelInput, Fintype.prod_sum_type]
  simp [exchangeFillingNativePairScreen]
omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem sum_lowerScreenLoss_embed (H K r : ℝ) (E : (Σ s, Fin (k s)) ≃ Label) (z : (∀ s : Option C, Configuration (B s))) :
    (∑ a : Label, Real.sin (F.lowerScreenAngle H K r a (embedInputSpeciesAt L M k E z)) ^ 2) =
      ∑ c, nativeLowerChartScreenLoss F H K r c
        ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩ := by
  let g (a : Label) := Real.sin (F.lowerScreenAngle H K r a (embedInputSpeciesAt L M k E z)) ^ 2
  change (∑ a, g a) = _
  rw [← Equiv.sum_comp E g, Fintype.sum_sigma, Fintype.sum_option]
  have hZero (i : Fin (k none)) : g (E ⟨none, i⟩) = 0 := by
    have hPoint : embedInputSpeciesAt L M k E z (E ⟨none, i⟩) = Sum.inl (z none i) :=
      embedInputSpeciesAt_apply (L := L) (M := M) k E z ⟨none, i⟩
    simp [g, lowerScreenAngle, hPoint]
  simp only [hZero, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [F.lowerScreenAngle_eq_manyChartScreenAngle,
    manyChartScreenAngle_embed_auxiliary F k E (fun _ ↦ ζ H K) r false z c i]
  exact congrArg (fun θ ↦ Real.sin θ ^ 2) (lowerNativeScreenAngle_eq_cross F H K r c ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩ i)

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem lowerScreenLoss_le_chartCollision (c : C) {H K r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hSmall : 3 * r ≤ K / 8) (hL : H ≤ L.val) (hM : H ≤ M.val)
    (z : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M)) :
    ENNReal.ofReal (nativeLowerChartScreenLoss F H K r c z.1 z.2) ≤
      F.lowerScreenCollision H K r c z := by
  let W := exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K
  let R := localExchangeCollisionRegion M W (localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c)) (3 * r)
  let q (a : Fin z.2.1) (i : Fin z.1.1) :=
    exchangeFillingCrossTorusPairTest L M (F.physicalOrigin c) (F.auxiliaryOrigin c) r (ζ H K) (z.1.2 i) (z.2.2 a)
  let P (a : Fin z.2.1) (i : Fin z.1.1) := (z.1.2 i, z.2.2 a) ∈ R
  have hQ (a : Fin z.2.1) (i : Fin z.1.1) (h : ¬ P a i) : q a i = 0 := by
    by_contra hn
    have hC := exchangeFillingNativeCrossTorus_activeLowerCollar L M (F.physicalOrigin c) (F.auxiliaryOrigin c)
      hL hM hK hr hSmall hn
    exact h ⟨hC.1, by simpa only [torusDistance_comm, Prod.fst, Prod.snd] using hC.2⟩
  have hLoss := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) ↦
    exchangeScreenAngle_loss_le Finset.univ (q a) (P a) (fun i _ ↦ hQ a i))
  refine (ENNReal.ofReal_le_ofReal hLoss).trans_eq ?_
  unfold lowerScreenCollision localExchangeCrossCollision
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ Finset.sum_nonneg (fun i _ ↦ by split <;> norm_num)), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ by split <;> norm_num)]
  apply Finset.sum_congr rfl
  intro i _
  change ENNReal.ofReal (if P a i then 1 else 0) = R.indicator (fun _ ↦ 1) (z.1.2 i, z.2.2 a)
  by_cases h : (z.1.2 i, z.2.2 a) ∈ R <;> simp [P, h]
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The lower discard probability on the original true symmetric wave is
bounded by the chart-local mixed collision expectations. -/
theorem lintegral_symmetricProduct_lowerScreenLoss_le_collision {H K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalLower H K) (hSmall : 3 * r ≤ K / 8)
    (E : (Σ s, Fin (k s)) ≃ Label) (u : ∀ s, Jet (B s))
    (hBos : ∀ s, IsBosonic (B s) (u s).1) (hNorm : ∀ s, ‖(u s).1‖ = 1) :
    (∫⁻ x, ENNReal.ofReal (∑ a : Label, Real.sin (F.lowerScreenAngle H K r a x) ^ 2) *
      ENNReal.ofReal (‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2) ∂ν) ≤
      ∑ c, ∫⁻ xy : Configuration (B none) × Configuration (B (some c)),
        F.lowerScreenCollision H K r c (⟨k none, xy.1⟩, ⟨k (some c), xy.2⟩)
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
    F.lowerScreenCollision H K r c (⟨k none, xy.1⟩, ⟨k (some c), xy.2⟩)
  have hL (c : C) : H ≤ L.val := hF.1 c ▸ F.physicalFits c
  have hM (c : C) : H ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  have hG (c : C) : Measurable (G c) := (F.measurable_lowerScreenCollision H K r c).comp
    (((measurable_coherentPosition_mk (k none)).comp measurable_fst).prodMk
      ((measurable_coherentPosition_mk (k (some c))).comp measurable_snd))
  let g (x : Label → X) := ∑ a : Label, Real.sin (F.lowerScreenAngle H K r a x) ^ 2
  have hg : Measurable g := Finset.measurable_fun_sum _ (fun a _ ↦
    (Real.continuous_sin.measurable.comp (F.measurable_lowerScreenAngle H K r a)).pow_const 2)
  have hg₀ (x : Label → X) : 0 ≤ g x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hB (x : Label → X) : g x ≤ (N : ℕ) := by
    calc
      _ ≤ ∑ _ : Label, (1 : ℝ) := Finset.sum_le_sum (fun _ _ ↦ Real.sin_sq_le_one _)
      _ = _ := by simp
  have hSym (p : Equiv.Perm Label) (x : Label → X) : g (x ∘ p) = g x := by
    unfold g
    simp_rw [F.lowerScreenAngle_relabel H K r p x]
    exact Equiv.sum_comp p (fun a ↦ Real.sin (F.lowerScreenAngle H K r a x) ^ 2)
  have hEach (c : C) : Measurable (fun z : (∀ s : Option C, Configuration (B s)) ↦ G c (z none, z (some c))) :=
    (hG c).comp ((measurable_pi_apply none).prodMk (measurable_pi_apply (some c)))
  let T (z : (∀ s : Option C, Configuration (B s))) := ∑ c, G c (z none, z (some c))
  have hT : Measurable T := Finset.measurable_fun_sum _ (fun c _ ↦ hEach c)
  have hDensity : Measurable (fun z : (∀ s : Option C, Configuration (B s)) ↦ ∏ s, w s (z s)) :=
    Finset.measurable_prod _ (fun s _ ↦ (hw s).comp (measurable_pi_apply s))
  change (∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal (‖(symmetricProductJetAt L M k E u).1 x‖ ^ 2) ∂ν) ≤ _
  rw [lintegral_symmetricProductJetAt_weightedPosition_embed L M k E u hBos g hg hg₀ _ hB hSym]
  calc
    _ ≤ ∫⁻ z : (∀ s : Option C, Configuration (B s)), T z * (∏ s, w s (z s)) ∂Measure.pi V := by
      apply lintegral_mono
      intro z
      apply mul_le_mul_of_nonneg_right _ zero_le
      rw [show g (embedInputSpeciesAt L M k E z) = _ from F.sum_lowerScreenLoss_embed k H K r E z]
      have hNonneg (c : C) : 0 ≤ nativeLowerChartScreenLoss F H K r c ⟨k none, z none⟩ ⟨k (some c), z (some c)⟩ :=
        Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
      exact (ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ hNonneg c)).le.trans
        (Finset.sum_le_sum (fun c _ ↦ F.lowerScreenLoss_le_chartCollision c hK hr hSmall (hL c) (hM c)
          (⟨k none, z none⟩, ⟨k (some c), z (some c)⟩)))
    _ = ∫⁻ z, T z ∂Measure.pi P := by
      rw [← hLaw, lintegral_withDensity_eq_lintegral_mul (Measure.pi V) hDensity hT]
      exact lintegral_congr (fun _ ↦ mul_comm _ _)
    _ = _ := by
      unfold T
      rw [lintegral_finsetSum _ (fun c _ ↦ hEach c)]
      exact Finset.sum_congr rfl (fun c _ ↦ (measurePreserving_physicalChart_eval L M k P c).lintegral_comp (hG c))

end
end ExchangeFillingNativeChartFamily
end BoseEinstein





