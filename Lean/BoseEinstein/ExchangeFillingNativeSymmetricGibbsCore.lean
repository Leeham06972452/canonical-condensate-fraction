import BoseEinstein.ExchangeFillingNativeGibbsCoreSequence
import BoseEinstein.ExchangeFillingNativeRetainedSmoothSlice

/-! The native Gibbs product approximants are pointwise symmetric. -/

namespace BoseEinstein

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section

open private exchangeFillingLabelReindexJet continuous_exchangeFillingLabelReindexJet
  exchangeFillingLabelReindex_smooth exchangeFillingLabelReindexJet_smooth
  from BoseEinstein.ExchangeFillingNativeProductGraph

variable (b c : Box)

local notation "InPoint" => Torus b.side ⊕ Torus c.side
local notation "Labels" => Fin b.particles ⊕ Fin c.particles

private theorem exchangeFillingPointwiseOrderedSymmetrize_symmetric
    (U : (Labels → InPoint) → ℂ) (p : Equiv.Perm Labels) (x : Labels → InPoint) :
    exchangeFillingPointwiseOrderedSymmetrize b c U (x ∘ p) = exchangeFillingPointwiseOrderedSymmetrize b c U x := by
  let e : Equiv.Perm (Equiv.Perm Labels) :=
    ⟨fun q ↦ q.trans p, fun q ↦ q.trans p.symm, fun q ↦ by ext i; simp, fun q ↦ by ext i; simp⟩
  unfold exchangeFillingPointwiseOrderedSymmetrize
  exact congrArg (_ * ·) (Equiv.sum_comp e (fun q ↦ U (x ∘ q)))

private theorem exchangeFillingNativeProductSmoothValueAt_symmetric {N : ℕ}
    (hN : b.particles + c.particles = N) (f : Configuration b → ℂ) (g : Configuration c → ℂ)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → InPoint) :
    exchangeFillingNativeProductSmoothValue b c f g ((x ∘ σ) ∘ finCongr hN) =
      exchangeFillingNativeProductSmoothValue b c f g (x ∘ finCongr hN) := by
  let e : Labels ≃ Fin N := finSumFinEquiv.trans (finCongr hN)
  let τ : Equiv.Perm Labels := e.trans (σ.trans e.symm)
  have h : ((x ∘ σ) ∘ finCongr hN) ∘ (finSumFinEquiv : Labels ≃ Fin (b.particles + c.particles)) =
      (x ∘ e) ∘ τ := by
    funext i
    simp [τ, e, Function.comp_apply]
  unfold exchangeFillingNativeProductSmoothValue
  rw [h, exchangeFillingPointwiseOrderedSymmetrize_symmetric]
  rfl

set_option maxHeartbeats 1200000 in
/-- The true tensor-form input admits smooth native approximants in the
same physical number sector and with exact bosonic symmetry at each
configuration. -/
theorem exists_exchangeFillingNativeSymmetricProductJet_sequence {N : ℕ}
    (hN : b.particles + c.particles = N) (o : Torus b.side) (p : Torus c.side)
    {v w : Interaction} {u : Jet b} {z : Jet c}
    (hu : u ∈ formDomain b v) (hz : z ∈ formDomain c w) :
    ∃ (U : ℕ → (Fin N → InPoint) → ℂ) (hU : ∀ k, ExchangeFillingInputSmooth o p (U k)),
      (∀ k x, localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ b.particles → U k x = 0) ∧
      (∀ k (σ : Equiv.Perm (Fin N)) x, U k (x ∘ σ) = U k x) ∧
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
  have hS (k : ℕ) : ExchangeFillingInputSmooth o p (U k) :=
    exchangeFillingLabelReindex_smooth b.side c.side o p E
      (exchangeFillingNativeProductSmoothValue_smooth b c o p (f k) (g k))
  refine ⟨U, hS, ?_, fun k ↦ exchangeFillingNativeProductSmoothValueAt_symmetric b c hN (f k).toFun (g k).toFun, ?_⟩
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
