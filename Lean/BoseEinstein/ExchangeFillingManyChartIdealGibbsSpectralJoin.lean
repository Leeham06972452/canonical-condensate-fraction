import BoseEinstein.ExchangeFillingManyChartIdealFockSpectrum
import BoseEinstein.ExchangeFillingManyChartCanonicalPhysicalFreeEnergy
import BoseEinstein.ExchangeFillingManyChartIdealGibbsOutput
import BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe

/-! The original canonical and massive ideal labels in the common simultaneous spectrum. -/
namespace BoseEinstein

open MeasureTheory ExchangeFillingNativeChartFamily
open scoped BigOperators Classical ENNReal InnerProductSpace
noncomputable section

variable {C : Type} [Fintype C] {b : Box} {v : Interaction}
variable (s : SectorSpectralTrial b v) (M : SideLength) (w : BoundedRepulsion)
variable {β u : ℝ} (hβ : 0 < β) (hu : 0 < u)

/-- The actual fixed-number physical factor and the actual independent massive ideal spectra. -/
def manyChartIdealFockFactors : ∀ t : Option C,
    FockSpectralTrial (inputSpeciesSide b.side M t) (manyChartIdealInputInteraction v w t)
  | none => s.asFockTrial
  | some _ => manyChartIdealInputFock M w hβ hu

/-- Embed each original label into the full spectral index of the same independent factor. -/
private def canonicalFixedFockLabel (x : s.Index) : s.asFockTrial.FullSpectralIndex :=
  let hn : 0 < s.asFockTrial.numberWeight b.particles := by simp
  ⟨⟨b.particles, hn⟩, by rw [s.asFockTrial_sector]; exact x⟩

def manyChartIdealFockLabel (j : ManyChartIdealInputLabel s C) :
    ∀ t : Option C, (manyChartIdealFockFactors s M w hβ hu t).FullSpectralIndex
  | none => canonicalFixedFockLabel s j.1
  | some c => manyChartIdealInputFockIndex M w hβ hu (j.2 c)

omit [Fintype C] in
theorem manyChartIdealFockLabel_injective :
    Function.Injective (manyChartIdealFockLabel (C := C) s M w hβ hu) := by
  intro j k h
  apply Prod.ext
  · have he := congrFun h none
    exact (Sigma.mk.inj_iff.mp he).2.eq
  · funext c
    exact manyChartIdealInputFockIndex_injective M w hβ hu (congrFun h (some c))

theorem manyChartIdealFockLabel_weight (j : ManyChartIdealInputLabel s C) :
    (∏ t : Option C, (manyChartIdealFockFactors s M w hβ hu t).fullSpectralWeight
      (manyChartIdealFockLabel s M w hβ hu j t)) = manyChartIdealInputWeight s M β u j := by
  rw [Fintype.prod_option]
  have hNone : (manyChartIdealFockFactors s M w hβ hu (none : Option C)).fullSpectralWeight
      (manyChartIdealFockLabel s M w hβ hu j none) = s.weight j.1 := by
    change s.asFockTrial.numberWeight b.particles * s.weight j.1 = _
    simp
  rw [hNone]
  unfold manyChartIdealInputWeight
  congr 1
  exact Finset.prod_congr rfl fun c _ ↦ manyChartIdealInputFockIndex_weight M w hβ hu (j.2 c)

omit [Fintype C] in
theorem manyChartIdealFockLabel_counts (j : ManyChartIdealInputLabel s C) :
    nativeGibbsSpeciesCounts b.side M (manyChartIdealInputInteraction v w) (manyChartIdealFockFactors s M w hβ hu)
      (manyChartIdealFockLabel s M w hβ hu j) = manyChartIdealInputNumberBySpecies (b := b) j.2 := by
  funext t
  cases t <;> rfl

private abbrev chartIdealNativeIndex (j : ManyChartIdealInputLabel s C) := manyChartIdealFockLabel s M w hβ hu j
private abbrev chartIdealNativeInputs := manyChartIdealFockFactors (C := C) s M w hβ hu
private abbrev chartIdealNativeInteraction := manyChartIdealInputInteraction (C := C) v w

private theorem nativeGibbsTotalIndexEquiv_at_total {v₀ : Option C → Interaction}
    (L M : SideLength) (input : ∀ t, FockSpectralTrial (inputSpeciesSide L M t) (v₀ t))
    (x : ∀ t, (input t).FullSpectralIndex) (n : ℕ) (hn : nativeGibbsTotalCount L M v₀ input x = n) :
    nativeGibbsTotalIndexEquiv L M v₀ input x =
      ⟨n, ⟨⟨nativeGibbsSpeciesCounts L M v₀ input x, hn⟩, fun t ↦ ⟨(x t).1.property, (x t).2⟩⟩⟩ := by
  subst n
  rfl

omit [Fintype C] in
private theorem heq_ideal_jet_families {k q : Option C → ℕ} (h : k = q)
    {U : ∀ t, Jet (inputSpeciesBox b.side M k t)} {V : ∀ t, Jet (inputSpeciesBox b.side M q t)}
    (hPt : ∀ t, HEq (U t) (V t)) : HEq U V := by
  subst q
  exact heq_of_eq (funext fun t ↦ eq_of_heq (hPt t))

omit [Fintype C] in
private theorem manyChartIdealFockJets_heq (j : ManyChartIdealInputLabel s C) :
    HEq (nativeGibbsSectorJet b.side M (chartIdealNativeInteraction (C := C) (v := v) w)
      (chartIdealNativeInputs (C := C) s M w hβ hu)
      (nativeGibbsSpeciesCounts b.side M _ (chartIdealNativeInputs (C := C) s M w hβ hu)
        (chartIdealNativeIndex s M w hβ hu j))
      (fun t ↦ ⟨(chartIdealNativeIndex s M w hβ hu j t).1.property, (chartIdealNativeIndex s M w hβ hu j t).2⟩))
      (manyChartIdealInputJet s M w j) := by
  apply heq_ideal_jet_families M (manyChartIdealFockLabel_counts s M w hβ hu j)
  intro t
  cases t <;> rfl

variable [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]

private theorem upperProductOccupations_eq_of_counts_eq (F : ExchangeFillingNativeChartFamily C b.side M)
    (K r : ℝ) (m : ℕ) {k q : Option C → ℕ} (hK : k = q)
    (U : ∀ t, Jet (inputSpeciesBox b.side M k t)) (V : ∀ t, Jet (inputSpeciesBox b.side M q t)) (hUV : HEq U V)
    (hk : Fintype.card (Σ t, Fin (k t)) = Fintype.card (Fin (m + 1)))
    (hq : Fintype.card (Σ t, Fin (q t)) = Fintype.card (Fin (m + 1))) :
    F.upperProductOccupations K r k (Fintype.equivOfCardEq hk) U =
      F.upperProductOccupations K r q (Fintype.equivOfCardEq hq) V := by
  subst q
  have h := eq_of_heq hUV
  subst V
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The measured ideal-output trial uses exactly the same wave as the
canonical simultaneous Fock spectral exchange after inserting its original label. -/
theorem manyChartIdealUpperOutput_eq_nativeGibbsPhysicalExchange
    (F : ExchangeFillingNativeChartFamily C b.side M) (K r : ℝ) (hb : 0 < b.particles)
    (j : ManyChartIdealInputLabel s C) :
    F.nativeGibbsPhysicalExchangeWave (chartIdealNativeInteraction (C := C) (v := v) w)
      (chartIdealNativeInputs (C := C) s M w hβ hu) false 0 K r (chartIdealNativeIndex s M w hβ hu j) =
      auxiliaryPhysicalOccupationWave (manyChartIdealInputLastLabel (b := b) j.2 + 1)
        (manyChartIdealUpperOutput F K r s w hb j) := by
  let v₀ := chartIdealNativeInteraction (C := C) (v := v) w
  let in₀ := chartIdealNativeInputs (C := C) s M w hβ hu
  let x := chartIdealNativeIndex s M w hβ hu j
  let m := manyChartIdealInputLastLabel (b := b) j.2
  let k := nativeGibbsSpeciesCounts b.side M v₀ in₀ x
  let q := manyChartIdealInputNumberBySpecies (b := b) j.2
  have hK : k = q := manyChartIdealFockLabel_counts s M w hβ hu j
  have hN : nativeGibbsTotalCount b.side M v₀ in₀ x = m + 1 := by
    change (∑ t, k t) = m + 1
    rw [hK, manyChartIdealInputLastLabel_add_one hb j.2]
    rfl
  let Q : NativeGibbsTotalIndex b.side M v₀ in₀ (m + 1) :=
    ⟨⟨k, hN⟩, fun t ↦ ⟨(x t).1.property, (x t).2⟩⟩
  let G (W : ExchangeOccupationHilbertSum (I := Fin (m + 1)) (outputSpeciesVolume b.side M (C := C))) :=
    auxiliaryPhysicalOccupationWave (m + 1) W
  unfold nativeGibbsPhysicalExchangeWave nativeGibbsUpperExchangeWave nativeGibbsExchangeWave
  simp only [Function.comp_apply, Bool.false_eq_true, ite_false]
  rw [nativeGibbsTotalIndexEquiv_at_total b.side M in₀ x (m + 1) hN]
  change G (F.nativeGibbsOutputOccupations v₀ in₀ _ _ _ _ (m + 1) Q) = G (manyChartIdealUpperOutput F K r s w hb j)
  apply congrArg G
  change F.upperProductOccupations K r k (nativeGibbsLabelEquiv (m + 1) Q.1)
    (nativeGibbsSectorJet b.side M v₀ in₀ k Q.2) =
      F.upperProductOccupations K r q (manyChartIdealInputLabels hb j.2) (manyChartIdealInputJet s M w j)
  exact upperProductOccupations_eq_of_counts_eq M F K r m hK _ _ (manyChartIdealFockJets_heq s M w hβ hu j) _ _

/-- The original measured canonical and massive ideal upper exchange is an
orthonormal spectrum on exactly the original labels. -/
theorem orthonormal_manyChartIdealUpperPhysicalOutput
    (F : ExchangeFillingNativeChartFamily C b.side M) (K r : ℝ) (hb : 0 < b.particles) :
    Orthonormal ℂ (fun j : ManyChartIdealInputLabel s C ↦
      auxiliaryPhysicalOccupationWave (manyChartIdealInputLastLabel (b := b) j.2 + 1)
        (manyChartIdealUpperOutput F K r s w hb j)) := by
  have happ : (0 : ℝ) < 1 := zero_lt_one
  have h := (F.orthonormal_nativeGibbsPhysicalExchangeWave (chartIdealNativeInteraction (C := C) (v := v) w)
    (chartIdealNativeInputs (C := C) s M w happ happ) false 0 K r).comp
      (chartIdealNativeIndex s M w happ happ) (manyChartIdealFockLabel_injective s M w happ happ)
  convert h using 1
  funext j
  exact (manyChartIdealUpperOutput_eq_nativeGibbsPhysicalExchange s M w happ happ F K r hb j).symm

end
end BoseEinstein
