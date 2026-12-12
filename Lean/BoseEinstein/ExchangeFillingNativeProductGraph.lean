import BoseEinstein.ExchangeFillingNativeSymmetricInputJet
import BoseEinstein.ExchangeFillingNativeFockProduct

/-! Smooth product core approximation in the actual native input Fock coordinates. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section

open private exchangeFillingLabelReindex measurePreserving_exchangeFillingLabelReindex
  from BoseEinstein.ExchangeFillingNativeFockProduct
open private orderedProductL2 from BoseEinstein.ExchangeFillingNativeBosonicProduct

section Reindex

variable (L M : SideLength) {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

local notation "Point" => Torus L ⊕ Torus M
local notation "WaveI" => Lp ℂ 2 (Measure.pi fun _ : I ↦ localExchangeSumVolume L M)
local notation "WaveJ" => Lp ℂ 2 (Measure.pi fun _ : J ↦ localExchangeSumVolume L M)

private def exchangeFillingLabelReindexJet (e : I ≃ J) (u : WaveI × (I × Fin 3 → WaveI)) :
    WaveJ × (J × Fin 3 → WaveJ) :=
  (exchangeFillingLabelReindex L M e u.1, fun q ↦ exchangeFillingLabelReindex L M e (u.2 (e.symm q.1, q.2)))

omit [DecidableEq I] [DecidableEq J] in
private theorem continuous_exchangeFillingLabelReindexJet (e : I ≃ J) :
    Continuous (exchangeFillingLabelReindexJet L M e) := by
  apply Continuous.prodMk
  · exact (exchangeFillingLabelReindex L M e).continuous.comp continuous_fst
  · apply continuous_pi
    intro q
    exact (exchangeFillingLabelReindex L M e).continuous.comp
      ((continuous_apply (e.symm q.1, q.2)).comp continuous_snd)

omit [DecidableEq I] [DecidableEq J] in
private theorem exchangeFillingLabelReindex_smooth (o : Torus L) (p : Torus M) (e : I ≃ J)
    {U : (I → Point) → ℂ} (hU : ExchangeFillingInputSmooth o p U) :
    ExchangeFillingInputSmooth o p (fun x : J → Point ↦ U (x ∘ e)) := by
  intro s
  exact (hU (s ∘ e)).comp (contDiff_pi.2 fun i ↦ contDiff_apply ℝ (Fin 3 → ℝ) (e i))

omit [Fintype I] [Fintype J] in
private theorem exchangeFillingInputDirectionalDerivative_reindex (e : I ≃ J)
    (a : J) (j : Fin 3) (U : (I → Point) → ℂ) :
    exchangeFillingInputDirectionalDerivative a j (fun x : J → Point ↦ U (x ∘ e)) =
      fun x ↦ exchangeFillingInputDirectionalDerivative (e.symm a) j U (x ∘ e) := by
  funext x
  unfold exchangeFillingInputDirectionalDerivative
  congr 1
  funext t
  apply congrArg U
  funext i
  by_cases hi : i = e.symm a
  · subst i
    simp [exchangeFillingInputShiftAt]
  · have hne : e i ≠ a := fun h ↦ hi (e.injective (h.trans (e.apply_symm_apply a).symm))
    simp [exchangeFillingInputShiftAt, Function.update_of_ne hi, Function.update_of_ne hne]

omit [DecidableEq I] [DecidableEq J] in
private theorem exchangeFillingLabelReindex_toLp (e : I ≃ J) {F : (I → Point) → ℂ}
    (hF : MemLp F 2 (Measure.pi fun _ : I ↦ localExchangeSumVolume L M))
    (hG : MemLp (fun x : J → Point ↦ F (x ∘ e)) 2 (Measure.pi fun _ : J ↦ localExchangeSumVolume L M)) :
    exchangeFillingLabelReindex L M e (hF.toLp F) = hG.toLp (fun x ↦ F (x ∘ e)) := by
  let hE := measurePreserving_exchangeFillingLabelReindex L M e
  apply Lp.ext
  have hMid : (fun x : J → Point ↦ hF.toLp F (x ∘ e)) =ᵐ[Measure.pi fun _ : J ↦ localExchangeSumVolume L M]
      fun x ↦ F (x ∘ e) := hE.quasiMeasurePreserving.ae hF.coeFn_toLp
  exact (Lp.coeFn_compMeasurePreserving (hF.toLp F) hE).trans
    (hMid.trans hG.coeFn_toLp.symm)

private theorem exchangeFillingLabelReindexJet_smooth (o : Torus L) (p : Torus M) (e : I ≃ J)
    {U : (I → Point) → ℂ} (hU : ExchangeFillingInputSmooth o p U) :
    let V (x : J → Point) := U (x ∘ e)
    let h₁ := memLp_exchangeFillingInputSmooth o p hU
    let h₂ := memLp_exchangeFillingInputSmooth o p (exchangeFillingLabelReindex_smooth L M o p e hU)
    exchangeFillingLabelReindexJet L M e
      (h₁.1.toLp U, fun q : I × Fin 3 ↦ (h₁.2 q.1 q.2).toLp
        (exchangeFillingInputDirectionalDerivative q.1 q.2 U)) =
      (h₂.1.toLp V, fun q : J × Fin 3 ↦ (h₂.2 q.1 q.2).toLp
        (exchangeFillingInputDirectionalDerivative q.1 q.2 V)) := by
  intro V h₁ h₂
  apply Prod.ext
  · exact exchangeFillingLabelReindex_toLp L M e h₁.1 h₂.1
  · funext q
    have h := exchangeFillingInputDirectionalDerivative_reindex L M e q.1 q.2 U
    have hLp : MemLp (fun x : J → Point ↦
        exchangeFillingInputDirectionalDerivative (e.symm q.1) q.2 U (x ∘ e)) 2
        (Measure.pi fun _ : J ↦ localExchangeSumVolume L M) := h ▸ h₂.2 q.1 q.2
    exact (exchangeFillingLabelReindex_toLp L M e (h₁.2 (e.symm q.1) q.2) hLp).trans (by
      apply Lp.ext
      exact hLp.coeFn_toLp.trans (by rw [← h]; exact (h₂.2 q.1 q.2).coeFn_toLp.symm))

end Reindex

variable (b c : Box)

local notation "Count" => b.particles + c.particles
local notation "InPoint" => Torus b.side ⊕ Torus c.side
local notation "inputVolume" => Measure.pi fun _ : Fin Count ↦ localExchangeSumVolume b.side c.side
local notation "InputL2" => Lp ℂ 2 inputVolume

/-- The native input wave and its derivatives obtained from the product
of two sector form jets. -/
def exchangeFillingNativeProductJet (u : Jet b) (v : Jet c) :
    InputL2 × (Fin Count × Fin 3 → InputL2) :=
  exchangeFillingLabelReindexJet b.side c.side finSumFinEquiv
    (exchangeFillingOrderedSymmetricJet b c
      (exchangeFillingOrderedInputJet b c (exchangeFillingProductJet b c u v)))

theorem continuous_exchangeFillingNativeProductJet :
    Continuous (fun uv : Jet b × Jet c ↦ exchangeFillingNativeProductJet b c uv.1 uv.2) :=
  (continuous_exchangeFillingLabelReindexJet b.side c.side finSumFinEquiv).comp
    ((continuous_exchangeFillingOrderedSymmetricJet b c).comp
      ((continuous_exchangeFillingOrderedInputJet b c).comp (continuous_exchangeFillingProductJet b c)))

/-- The wave component of the native product jet is the tensor used by
the actual Fock exchange in its total-number sector. -/
theorem exchangeFillingNativeProductJet_fst (u : Jet b) (v : Jet c)
    (hu : IsBosonic b u.1) (hv : IsBosonic c v.1) :
    (exchangeFillingNativeProductJet b c u v).1 =
      ((exchangeFillingNativeFockTensor b c
        ⟨u.1, (mem_bosonicSubmodule b _).2 hu⟩ ⟨v.1, (mem_bosonicSubmodule c _).2 hv⟩) Count).val := by
  rw [exchangeFillingNativeFockTensor, lp.single_apply_self]
  rfl

/-- The pointwise wave of a pair of smooth Dirichlet or periodic input
tests, with the actual bosonic normalization and total-number labels. -/
def exchangeFillingNativeProductSmoothValue (f : Configuration b → ℂ) (g : Configuration c → ℂ)
    (x : Fin Count → InPoint) : ℂ :=
  exchangeFillingPointwiseOrderedSymmetrize b c (exchangeFillingNativeProductValue b c f g)
    (x ∘ (finSumFinEquiv : Fin b.particles ⊕ Fin c.particles ≃ Fin Count))

theorem exchangeFillingNativeProductSmoothValue_smooth (o : Torus b.side) (p : Torus c.side)
    {v w : Interaction} (f : SmoothTest b v) (g : SmoothTest c w) :
    ExchangeFillingInputSmooth o p (exchangeFillingNativeProductSmoothValue b c f.toFun g.toFun) :=
  exchangeFillingLabelReindex_smooth b.side c.side o p finSumFinEquiv
    (exchangeFillingPointwiseOrderedSymmetrize_smooth b c o p (exchangeFillingNativeProductValue_smooth b c o p f g))

theorem exchangeFillingNativeProductSmoothValue_fixedPhysicalNumber (f : Configuration b → ℂ)
    (g : Configuration c → ℂ) (x : Fin Count → InPoint)
    (hx : localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ b.particles) :
    exchangeFillingNativeProductSmoothValue b c f g x = 0 := by
  apply exchangeFillingPointwiseOrderedSymmetrize_fixedPhysicalNumber b c b.particles
    (exchangeFillingNativeProductValue_fixedPhysicalNumber b c f g)
  have hCount :
      localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ (x ∘
        (finSumFinEquiv : Fin b.particles ⊕ Fin c.particles ≃ Fin Count))) =
      localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) :=
    Equiv.sum_comp finSumFinEquiv (fun i ↦ if exchangeFillingInputPhysicalTag (x i) then 0 else 1)
  rwa [hCount]

set_option maxHeartbeats 1200000 in
theorem exchangeFillingNativeProductJet_smooth (o : Torus b.side) (p : Torus c.side)
    {v w : Interaction} (f : SmoothTest b v) (g : SmoothTest c w) :
    let U := exchangeFillingNativeProductSmoothValue b c f.toFun g.toFun
    let hU := memLp_exchangeFillingInputSmooth o p (exchangeFillingNativeProductSmoothValue_smooth b c o p f g)
    exchangeFillingNativeProductJet b c f.jet g.jet =
      (hU.1.toLp U, fun q : Fin Count × Fin 3 ↦ (hU.2 q.1 q.2).toLp
        (exchangeFillingInputDirectionalDerivative q.1 q.2 U)) := by
  intro U hU
  unfold exchangeFillingNativeProductJet
  rw [exchangeFillingOrderedInputJet_smooth b c f g o p]
  rw [exchangeFillingOrderedSymmetricJet_smooth b c o p (exchangeFillingNativeProductValue_smooth b c o p f g)]
  exact exchangeFillingLabelReindexJet_smooth b.side c.side o p finSumFinEquiv
    (exchangeFillingPointwiseOrderedSymmetrize_smooth b c o p
      (exchangeFillingNativeProductValue_smooth b c o p f g))

end
end BoseEinstein
