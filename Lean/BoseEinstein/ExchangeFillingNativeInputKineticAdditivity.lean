import BoseEinstein.ExchangeFillingNativeInputKineticNormalization
import BoseEinstein.ExchangeFillingNativeProductGraph

/-! Exact tensor additivity of the native input kinetic form. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section

open private exists_split_orderedStabilizingPermutation from BoseEinstein.ExchangeFillingNativeBosonicProduct
open private exchangeFillingPhysicalConfiguration exchangeFillingAuxiliaryConfiguration
  from BoseEinstein.ExchangeFillingNativeProductInput
open private exchangeFillingInputDirectionalDerivative_reindex exchangeFillingLabelReindexJet
  from BoseEinstein.ExchangeFillingNativeProductGraph
open private exchangeFillingLabelReindex from BoseEinstein.ExchangeFillingNativeFockProduct
open private norm_cutProductL2 from BoseEinstein.ExchangeFillingGibbsProductCore
open private waveRelabel_ae measurePreserving_waveRelabel from BoseEinstein.ExchangeFillingCoordinateRotationWave

variable (b c : Box)

local notation "Labels" => Fin b.particles ⊕ Fin c.particles
local notation "Point" => Torus b.side ⊕ Torus c.side
local notation "pointVolume" => localExchangeSumVolume b.side c.side
local notation "nativeVolume" => Measure.pi fun _ : Labels ↦ pointVolume
local notation "Directions" => Labels × Fin 3

local instance : IsFiniteMeasure pointVolume := by unfold localExchangeSumVolume; infer_instance

private theorem exchangeFillingNativeProductValue_stabilizer (f : Configuration b → ℂ) (g : Configuration c → ℂ)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f (relabelConfiguration b σ X) = f X)
    (hg : ∀ (σ : Equiv.Perm (Fin c.particles)) Y, g (relabelConfiguration c σ Y) = g Y)
    (p : Equiv.Perm Labels)
    (hp : exchangeFillingOrderedInputTag b c ∘ p = exchangeFillingOrderedInputTag b c) :
    (fun x : Labels → Point ↦ exchangeFillingNativeProductValue b c f g (x ∘ p)) =
      exchangeFillingNativeProductValue b c f g := by
  obtain ⟨pL, pR, hL, hR⟩ := exists_split_orderedStabilizingPermutation b c p hp
  funext x
  have hGuard : x ∘ p ∈ exchangeFillingOrderedInputBranch b c ↔ x ∈ exchangeFillingOrderedInputBranch b c := by
    rw [mem_exchangeFillingOrderedInputBranch_iff, mem_exchangeFillingOrderedInputBranch_iff]
    constructor
    · intro h
      have hJoin : exchangeFillingInputPhysicalTag ∘ x ∘ p = exchangeFillingOrderedInputTag b c ∘ p :=
        h.trans hp.symm
      funext i
      obtain ⟨j, rfl⟩ := p.surjective i
      exact congrFun hJoin j
    · intro h
      exact (congrArg (· ∘ p) h).trans hp
  have hX : exchangeFillingPhysicalConfiguration b c (x ∘ p) =
      relabelConfiguration b pL (exchangeFillingPhysicalConfiguration b c x) := by
    funext i
    simp only [exchangeFillingPhysicalConfiguration, Function.comp_apply, hL, relabelConfiguration_apply]
  have hY : exchangeFillingAuxiliaryConfiguration b c (x ∘ p) =
      relabelConfiguration c pR (exchangeFillingAuxiliaryConfiguration b c x) := by
    funext i
    simp only [exchangeFillingAuxiliaryConfiguration, Function.comp_apply, hR, relabelConfiguration_apply]
  unfold exchangeFillingNativeProductValue
  rw [hGuard, hX, hY, hf, hg]

set_option maxHeartbeats 1500000 in
private theorem sum_norm_sq_exchangeFillingNativeProductJet_smooth (o : Torus b.side) (p : Torus c.side)
    {v w : Interaction} (f : SmoothTest b v) (g : SmoothTest c w)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X)
    (hg : ∀ (σ : Equiv.Perm (Fin c.particles)) Y, g.toFun (relabelConfiguration c σ Y) = g.toFun Y) :
    (∑ q, ‖(exchangeFillingNativeProductJet b c f.jet g.jet).2 q‖ ^ 2) =
      (∑ q, ‖f.jet.2 q‖ ^ 2) * ‖g.jet.1‖ ^ 2 + ‖f.jet.1‖ ^ 2 * ∑ q, ‖g.jet.2 q‖ ^ 2 := by
  let U := exchangeFillingNativeProductValue b c f.toFun g.toFun
  let hLp := memLp_exchangeFillingInputSmooth o p (exchangeFillingNativeProductValue_smooth b c o p f g)
  let O := exchangeFillingOrderedInputJet b c (exchangeFillingProductJet b c f.jet g.jet)
  let E : Labels ≃ Fin (b.particles + c.particles) := finSumFinEquiv
  let S := exchangeFillingOrderedSymmetricJet b c O
  have hO (q : Directions) : O.2 q = (hLp.2 q.1 q.2).toLp
      (exchangeFillingInputDirectionalDerivative q.1 q.2 U) := by
    change (exchangeFillingOrderedInputJet b c (exchangeFillingProductJet b c f.jet g.jet)).2 q = _
    rw [exchangeFillingOrderedInputJet_smooth b c f g o p]
  have hDer (q : Directions) : O.2 q =ᵐ[nativeVolume] exchangeFillingInputDirectionalDerivative q.1 q.2 U :=
    (hO q).symm ▸ (hLp.2 q.1 q.2).coeFn_toLp
  have hSupp (q : Directions) : ∀ᵐ x ∂nativeVolume, x ∉ exchangeFillingOrderedInputBranch b c → O.2 q x = 0 := by
    filter_upwards [hDer q] with x hx hOff
    rw [hx]
    obtain ⟨i, j⟩ := q
    cases i with
    | inl i =>
      change exchangeFillingInputDirectionalDerivative (Sum.inl i : Labels) j
        (exchangeFillingNativeProductValue b c f.toFun g.toFun) x = 0
      rw [exchangeFillingInputDirectionalDerivative_nativeProduct_left,
        exchangeFillingOrderedInputExtend, indicator_of_notMem hOff]
    | inr i =>
      change exchangeFillingInputDirectionalDerivative (Sum.inr i : Labels) j
        (exchangeFillingNativeProductValue b c f.toFun g.toFun) x = 0
      rw [exchangeFillingInputDirectionalDerivative_nativeProduct_right,
        exchangeFillingOrderedInputExtend, indicator_of_notMem hOff]
  have hStab (σ : Equiv.Perm Labels)
      (hσ : exchangeFillingOrderedInputTag b c ∘ σ = exchangeFillingOrderedInputTag b c) :
      exchangeFillingNativeRelabelPartial b c σ O.2 = O.2 := by
    funext q
    have hEq : (fun x : Labels → Point ↦ U (x ∘ σ)) = U :=
      exchangeFillingNativeProductValue_stabilizer b c f.toFun g.toFun hf hg σ hσ
    have hComp := exchangeFillingInputDirectionalDerivative_reindex b.side c.side σ q.1 q.2 U
    rw [hEq] at hComp
    have hMid : (fun x : Labels → Point ↦ O.2 (σ.symm q.1, q.2) (x ∘ σ)) =ᵐ[nativeVolume]
        fun x ↦ exchangeFillingInputDirectionalDerivative (σ.symm q.1) q.2 U (x ∘ σ) :=
      (measurePreserving_waveRelabel (μ := pointVolume) σ).quasiMeasurePreserving.ae (hDer (σ.symm q.1, q.2))
    apply Lp.ext
    exact (waveRelabel_ae σ (O.2 (σ.symm q.1, q.2))).trans
      (hMid.trans (by rw [← hComp]; exact (hDer q).symm))
  calc
    _ = ∑ q : Fin (b.particles + c.particles) × Fin 3, ‖S.2 (E.symm q.1, q.2)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro q _
      change ‖exchangeFillingLabelReindex b.side c.side E (S.2 (E.symm q.1, q.2))‖ ^ 2 = _
      rw [LinearIsometry.norm_map]
    _ = ∑ q : Directions, ‖S.2 q‖ ^ 2 :=
      Equiv.sum_comp (E.symm.prodCongr (Equiv.refl (Fin 3))) (fun q : Directions ↦ ‖S.2 q‖ ^ 2)
    _ = ∑ q : Directions, ‖O.2 q‖ ^ 2 := sum_norm_sq_exchangeFillingOrderedSymmetricJet_snd b c O hSupp hStab
    _ = _ := by
      let e : Direction b ⊕ Direction c ≃ Directions :=
        (Equiv.sumProdDistrib (Fin b.particles) (Fin c.particles) (Fin 3)).symm
      rw [← Equiv.sum_comp e (fun q : Directions ↦ ‖O.2 q‖ ^ 2), Fintype.sum_sum_type]
      change (∑ q : Direction b, ‖exchangeFillingOrderedInputIsometry b c (cutProductL2 (f.jet.2 q) g.jet.1)‖ ^ 2) +
          (∑ q : Direction c, ‖exchangeFillingOrderedInputIsometry b c (cutProductL2 f.jet.1 (g.jet.2 q))‖ ^ 2) = _
      simp_rw [LinearIsometry.norm_map, norm_cutProductL2, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]

set_option maxHeartbeats 1800000 in
/-- The closed native product kinetic energy is exactly the sum of the
factor kinetic energies weighted by the other factor's mass. -/
theorem sum_norm_sq_exchangeFillingNativeProductJet {v w : Interaction} {u : Jet b} {z : Jet c}
    (hu : u ∈ formDomain b v) (hz : z ∈ formDomain c w) :
    (∑ q, ‖(exchangeFillingNativeProductJet b c u z).2 q‖ ^ 2) =
      (∑ q, ‖u.2 q‖ ^ 2) * ‖z.1‖ ^ 2 + ‖u.1‖ ^ 2 * ∑ q, ‖z.2 q‖ ^ 2 := by
  obtain ⟨f, hf, hF⟩ := exists_exchangeFillingSmoothFormSeq b v hu
  obtain ⟨g, hg, hG⟩ := exists_exchangeFillingSmoothFormSeq c w hz
  have hPair : Tendsto (fun k ↦ ((f k).jet, (g k).jet)) atTop (𝓝 (u, z)) := hF.prodMk_nhds hG
  have hL : Continuous (fun uz : Jet b × Jet c ↦ ∑ q, ‖(exchangeFillingNativeProductJet b c uz.1 uz.2).2 q‖ ^ 2) :=
    continuous_finsetSum Finset.univ fun q _ ↦ (((continuous_apply q).comp
      (continuous_snd.comp (continuous_exchangeFillingNativeProductJet b c))).norm).pow 2
  have hB : Continuous (fun p₁ : Jet b ↦ ∑ q, ‖p₁.2 q‖ ^ 2) :=
    continuous_finsetSum Finset.univ fun q _ ↦ (((continuous_apply q).comp continuous_snd).norm).pow 2
  have hC : Continuous (fun p₁ : Jet c ↦ ∑ q, ‖p₁.2 q‖ ^ 2) :=
    continuous_finsetSum Finset.univ fun q _ ↦ (((continuous_apply q).comp continuous_snd).norm).pow 2
  have hNb : Continuous (fun p₁ : Jet b ↦ ‖p₁.1‖ ^ 2) := continuous_fst.norm.pow 2
  have hNc : Continuous (fun p₁ : Jet c ↦ ‖p₁.1‖ ^ 2) := continuous_fst.norm.pow 2
  have hR : Continuous (fun uz : Jet b × Jet c ↦
      (∑ q, ‖uz.1.2 q‖ ^ 2) * ‖uz.2.1‖ ^ 2 + ‖uz.1.1‖ ^ 2 * ∑ q, ‖uz.2.2 q‖ ^ 2) :=
    ((hB.comp continuous_fst).mul (hNc.comp continuous_snd)).add
      ((hNb.comp continuous_fst).mul (hC.comp continuous_snd))
  apply tendsto_nhds_unique ((hL.tendsto (u, z)).comp hPair)
  exact ((hR.tendsto (u, z)).comp hPair).congr fun k ↦
    (sum_norm_sq_exchangeFillingNativeProductJet_smooth b c 0 0 (f k) (g k) (hf k) (hg k)).symm

end
end BoseEinstein
