import BoseEinstein.ExchangeFillingNativeProductGraph

/-! Actual fixed-number native product-graph approximants of Gibbs form states. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section

open private exchangeFillingLabelReindexJet continuous_exchangeFillingLabelReindexJet
  exchangeFillingLabelReindex_smooth exchangeFillingLabelReindexJet_smooth
  from BoseEinstein.ExchangeFillingNativeProductGraph

variable (b c : Box)

local notation "InPoint" => Torus b.side ⊕ Torus c.side
local notation "inputVolume" => fun N ↦ Measure.pi fun _ : Fin N ↦ localExchangeSumVolume b.side c.side

/-- The actual product graph in a definitionally chosen total-number
sector, for use with the native kinetic balance. -/
def exchangeFillingNativeProductJetAt {N : ℕ} (hN : b.particles + c.particles = N)
    (u : Jet b) (v : Jet c) :
    Lp ℂ 2 (inputVolume N) × (Fin N × Fin 3 → Lp ℂ 2 (inputVolume N)) :=
  exchangeFillingLabelReindexJet b.side c.side (finCongr hN) (exchangeFillingNativeProductJet b c u v)

set_option maxHeartbeats 1200000 in
/-- For both bounded and hard-sphere inputs, the actual native product
graph is a strong limit of smooth native waves of the correct fixed
physical number. The approximants come from the two physical form
cores, so they retain the hard-core support of their source factors. -/
theorem exists_exchangeFillingNativeProductJet_sequence {N : ℕ}
    (hN : b.particles + c.particles = N) (o : Torus b.side) (p : Torus c.side)
    {v w : Interaction} {u : Jet b} {z : Jet c}
    (hu : u ∈ formDomain b v) (hz : z ∈ formDomain c w) :
    ∃ (U : ℕ → (Fin N → InPoint) → ℂ) (hU : ∀ k, ExchangeFillingInputSmooth o p (U k)),
      (∀ k x, localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ b.particles → U k x = 0) ∧
      Tendsto (fun k ↦
        let hLp := memLp_exchangeFillingInputSmooth o p (hU k)
        (hLp.1.toLp (U k), fun q : Fin N × Fin 3 ↦
          (hLp.2 q.1 q.2).toLp (exchangeFillingInputDirectionalDerivative q.1 q.2 (U k))))
        atTop (𝓝 (exchangeFillingNativeProductJetAt b c hN u z)) := by
  obtain ⟨f, _, hf⟩ := exists_exchangeFillingSmoothFormSeq b v hu
  obtain ⟨g, _, hg⟩ := exists_exchangeFillingSmoothFormSeq c w hz
  let E := finCongr hN
  let U (k : ℕ) (x : Fin N → InPoint) :=
    exchangeFillingNativeProductSmoothValue b c (f k).toFun (g k).toFun (x ∘ E)
  have hSmooth (k : ℕ) : ExchangeFillingInputSmooth o p (U k) :=
    exchangeFillingLabelReindex_smooth b.side c.side o p E
      (exchangeFillingNativeProductSmoothValue_smooth b c o p (f k) (g k))
  refine ⟨U, hSmooth, ?_, ?_⟩
  · intro k x hx
    apply exchangeFillingNativeProductSmoothValue_fixedPhysicalNumber
    have hCount : localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ (x ∘ E)) =
        localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) :=
      Equiv.sum_comp E (fun i ↦ if exchangeFillingInputPhysicalTag (x i) then 0 else 1)
    exact hCount ▸ hx
  · have hCont : Continuous (fun uv : Jet b × Jet c ↦ exchangeFillingNativeProductJetAt b c hN uv.1 uv.2) :=
      (continuous_exchangeFillingLabelReindexJet b.side c.side E).comp (continuous_exchangeFillingNativeProductJet b c)
    have hPair : Tendsto (fun k ↦ ((f k).jet, (g k).jet)) atTop (𝓝 (u, z)) := hf.prodMk_nhds hg
    refine ((hCont.tendsto (u, z)).comp hPair).congr fun k ↦ ?_
    change exchangeFillingNativeProductJetAt b c hN (f k).jet (g k).jet = _
    unfold exchangeFillingNativeProductJetAt
    rw [exchangeFillingNativeProductJet_smooth b c o p (f k) (g k)]
    exact exchangeFillingLabelReindexJet_smooth b.side c.side o p E
      (exchangeFillingNativeProductSmoothValue_smooth b c o p (f k) (g k))

end
end BoseEinstein
