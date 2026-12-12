import BoseEinstein.ExchangeFillingNativeGibbsKinetic
import BoseEinstein.ExchangeFillingNativeInputKineticAdditivity

/-! The total kinetic energy of the actual native Gibbs exchange. -/

namespace BoseEinstein

open Set MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section

open private exchangeFillingLabelReindex from BoseEinstein.ExchangeFillingNativeFockProduct
open private exchangeFillingLabelReindexJet from BoseEinstein.ExchangeFillingNativeProductGraph

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable (b c : Box)

local notation "InPoint" => Torus b.side ⊕ Torus c.side
local notation "outputPointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume b.side c.side)
  (volume : Measure (Torus c.side))

/-- Relabelling the form product by its total particle number leaves
its kinetic form equal to the actual two input kinetic forms. -/
theorem sum_norm_sq_exchangeFillingNativeProductJetAt {N : ℕ} (hN : b.particles + c.particles = N)
    {v w : Interaction} {u : Jet b} {z : Jet c} (hu : u ∈ formDomain b v) (hz : z ∈ formDomain c w) :
    (∑ q, ‖(exchangeFillingNativeProductJetAt b c hN u z).2 q‖ ^ 2) =
      (∑ q, ‖u.2 q‖ ^ 2) * ‖z.1‖ ^ 2 + ‖u.1‖ ^ 2 * ∑ q, ‖z.2 q‖ ^ 2 := by
  let E := finCongr hN
  calc
    _ = ∑ q : Fin N × Fin 3, ‖(exchangeFillingNativeProductJet b c u z).2 (E.symm q.1, q.2)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro q _
      change ‖exchangeFillingLabelReindex b.side c.side E
        ((exchangeFillingNativeProductJet b c u z).2 (E.symm q.1, q.2))‖ ^ 2 = _
      rw [LinearIsometry.norm_map]
    _ = _ := (Equiv.sum_comp (E.symm.prodCongr (Equiv.refl (Fin 3)))
      (fun q ↦ ‖(exchangeFillingNativeProductJet b c u z).2 q‖ ^ 2)).trans
        (sum_norm_sq_exchangeFillingNativeProductJet b c hu hz)

set_option maxHeartbeats 2000000 in
/-- The actual exchanged form states have total native kinetic energy
equal to the two tensor-product input costs plus the exact screening
and surviving rotation charges. -/
theorem exists_exchangeFillingNativeProduct_totalOutputKinetic {H δ : ℝ}
    (hL : H ≤ b.side.val) (hM : H ≤ c.side.val) (hδ : 0 < δ)
    (o : Torus b.side) (p : Torus c.side)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    {m : ℕ} (hCount : b.particles + c.particles = m + 1)
    (θ : Fin (m + 1) → (Fin (m + 1) → InPoint) → ℝ)
    (hθ : ExchangeFillingScreenAnglesSmooth o p θ)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (Cs Cr : Fin (m + 1) × Fin 3 → ℝ) (hCs : ∀ q, 0 ≤ Cs q) (hCr : ∀ q, 0 ≤ Cr q)
    (hs : ∀ q x, (∑ a, exchangeFillingInputDirectionalDerivative q.1 q.2 (θ a) x ^ 2) ≤ Cs q)
    (hr : ∀ q z, z ∈ localHalfOpenCube 0 H → fderiv ℝ φ z (Pi.single q.2 1) ^ 2 ≤ Cr q)
    {v w : Interaction} {u : Jet b} {z : Jet c} (hu : u ∈ formDomain b v) (hz : z ∈ formDomain c w) :
    let ν := Measure.pi fun _ : Fin (m + 1) ↦ localExchangeSumVolume b.side c.side
    let T := exchangeFillingNativeJointRotation o p hL hM θ (hθ.measurable o p) hPhysical φ
      hφ.continuous.measurable (fun _ hx ↦ localExchangeInset_subset hδ (hSupport hx)) (List.finRange (m + 1))
    let X := exchangeFillingNativeProductJetAt b c hCount u z
    ∃ e : Fin (m + 1) × Fin 3 → Lp ℂ 2 (Measure.pi fun _ : Fin (m + 1) ↦ outputPointVolume),
      (T X.1, e) ∈ closure (exchangeFillingNativeSmoothOutputJets b c o p (m + 1)) ∧
      (∑ q, ‖e q‖ ^ 2) = (∑ q, ‖u.2 q‖ ^ 2) * ‖z.1‖ ^ 2 + ‖u.1‖ ^ 2 * (∑ q, ‖z.2 q‖ ^ 2) +
        ∑ q : Fin (m + 1) × Fin 3,
          ∫ x, exchangeFillingNativeJointAngularWeight o p H φ q.1 q.2 θ x * ‖X.1 x‖ ^ 2 ∂ν := by
  intro ν T X
  obtain ⟨e, hGraph, hCost⟩ := exists_exchangeFillingNativeProduct_outputKinetic b c hL hM hδ o p hφ hSupport
    hCount θ hθ hPhysical Cs Cr hCs hCr hs hr hu hz
  refine ⟨e, hGraph, ?_⟩
  simp_rw [hCost, Finset.sum_add_distrib]
  rw [sum_norm_sq_exchangeFillingNativeProductJetAt b c hCount hu hz]

end
end BoseEinstein
