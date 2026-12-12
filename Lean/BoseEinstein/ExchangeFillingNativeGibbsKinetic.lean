import BoseEinstein.ExchangeFillingNativeGibbsCoreSequence
import BoseEinstein.ExchangeFillingNativeKineticWeightLimit

/-! The actual native exchange kinetic graph of physical and auxiliary form states. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable (b c : Box)

local notation "InPoint" => Torus b.side ⊕ Torus c.side
local notation "OutPoint" => ExchangeFillingChartPoint b.side c.side c.side
local notation "outputPointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume b.side c.side)
  (volume : Measure (Torus c.side))

/-- The actual native output first-order graph is the closure of these
smooth wave and directional derivative pairs. -/
def exchangeFillingNativeSmoothOutputJets (o : Torus b.side) (p : Torus c.side) (N : ℕ) :
    Set (Lp ℂ 2 (Measure.pi fun _ : Fin N ↦ outputPointVolume) ×
      (Fin N × Fin 3 → Lp ℂ 2 (Measure.pi fun _ : Fin N ↦ outputPointVolume))) :=
  {u | ∃ (V : (Fin N → OutPoint) → ℂ) (hV : ExchangeFillingChartSmooth o p p V)
      (hVLp : MemLp V 2 (Measure.pi fun _ : Fin N ↦ outputPointVolume)),
      u = (hVLp.toLp V, fun q : Fin N × Fin 3 ↦
        (memLp_exchangeFillingDirectionalDerivative o p hV q.1 q.2).toLp
          (exchangeFillingDirectionalDerivative q.1 q.2 V))}

set_option maxHeartbeats 1900000 in
/-- For an actual tensor of two physical form inputs the native output
wave belongs to the closed joint kinetic graph. The equality in every
direction keeps the exact screening and surviving rotation charges. -/
theorem exists_exchangeFillingNativeProduct_outputKinetic {H δ : ℝ}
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
      ∀ q, ‖e q‖ ^ 2 = ‖X.2 q‖ ^ 2 +
        ∫ x, exchangeFillingNativeJointAngularWeight o p H φ q.1 q.2 θ x * ‖X.1 x‖ ^ 2 ∂ν := by
  intro ν T X
  obtain ⟨U, hU, hNum, hT⟩ := exists_exchangeFillingNativeProductJet_sequence b c hCount o p hu hz
  let hLp (k : ℕ) := memLp_exchangeFillingInputSmooth o p (hU k)
  have hWv : Tendsto (fun k ↦ (hLp k).1.toLp (U k)) atTop (𝓝 X.1) :=
    (continuous_fst.tendsto X).comp hT
  have hDir (q : Fin (m + 1) × Fin 3) : Tendsto (fun k ↦ ((hLp k).2 q.1 q.2).toLp
      (exchangeFillingInputDirectionalDerivative q.1 q.2 (U k))) atTop (𝓝 (X.2 q)) :=
    (((continuous_apply q).comp continuous_snd).tendsto X).comp hT
  let order := List.finRange (m + 1)
  have hOrder : order.Nodup := List.nodup_finRange _
  have hAll (a : Fin (m + 1)) : a ∈ order := List.mem_finRange a
  obtain ⟨e, hG, _⟩ := exists_tendsto_exchangeFillingNativeJointJet o p hL hM hδ hφ hSupport θ hθ
    hPhysical b.particles order hOrder hAll Cs Cr hCs hCr hs hr U hU hNum X.1 X.2 hWv hDir
  let W (k : ℕ) := exchangeFillingPointwiseChartRotation o p H φ order (exchangeFillingNativeRoutingValue θ (U k))
  let hW (k : ℕ) := exchangeFillingPointwiseChartRotation_smooth o p p hδ hL hM hφ hSupport order
    (exchangeFillingNativeRoutingValue_smooth o p hθ (hU k))
  let D (k : ℕ) (q : Fin (m + 1) × Fin 3) :=
    (memLp_exchangeFillingDirectionalDerivative o p (hW k) q.1 q.2).toLp
      (exchangeFillingDirectionalDerivative q.1 q.2 (W k))
  have hG' : Tendsto (fun k ↦ (T ((hLp k).1.toLp (U k)), D k)) atTop (𝓝 (T X.1, e)) := hG
  refine ⟨e, ?_, ?_⟩
  · apply mem_closure_of_tendsto hG'
    apply Eventually.of_forall
    intro k
    have hRep : T ((hLp k).1.toLp (U k)) =ᵐ[Measure.pi fun _ ↦ outputPointVolume] W k :=
      exchangeFillingNativeJointRotation_ae o p hL hM θ (hθ.measurable o p) hPhysical φ
        hφ.continuous.measurable (fun _ hx ↦ localExchangeInset_subset hδ (hSupport hx)) order
        ((hLp k).1.toLp (U k)) (U k) (hLp k).1.coeFn_toLp
    have hWLP : MemLp (W k) 2 (Measure.pi fun _ ↦ outputPointVolume) :=
      (Lp.memLp (T ((hLp k).1.toLp (U k)))).ae_eq hRep
    refine ⟨W k, hW k, hWLP, Prod.ext ?_ rfl⟩
    exact Lp.ext (hRep.trans hWLP.coeFn_toLp.symm)
  · intro q
    have hE : Tendsto (fun k ↦ D k q) atTop (𝓝 (e q)) :=
      (((continuous_apply q).comp continuous_snd).tendsto (T X.1, e)).comp hG'
    exact norm_sq_exchangeFillingNativeJointDerivativeLimit_eq o p hL hM hδ hφ hSupport q.1 q.2 θ hθ
      hPhysical b.particles order hOrder (hAll q.1) (hCr q) (hs q) (hr q)
      U hU hNum X.1 (X.2 q) (e q) hWv (hDir q) hE

end
end BoseEinstein
