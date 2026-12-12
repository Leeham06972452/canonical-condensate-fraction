import BoseEinstein.SparseProbeBridgeBinCovariance

/-! Independence of the warm same-bridge residual from its complete two-bin record. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere.Wiener
open scoped NNReal ENNReal

open private sparseProbeBridgeBinRegressionOne sparseProbeBridgeBinRegressionTwo
  sparseProbeScalarBridgeIncrement_memLp from BoseEinstein.SparseProbeBridgeBinCovariance

noncomputable section

private theorem sparseProbeBridgeBinTime_bounds (u v : Time) (huv : u ≤ v) (q : Time) :
    (u : ℝ) ≤ (1 - (q : ℝ)) * (u : ℝ) + (q : ℝ) * (v : ℝ) ∧
      (1 - (q : ℝ)) * (u : ℝ) + (q : ℝ) * (v : ℝ) ≤ (v : ℝ) := by
  have hu : (u : ℝ) ≤ (v : ℝ) := huv
  constructor <;> linarith only [mul_nonneg (sub_nonneg.mpr q.property.2) (sub_nonneg.mpr hu),
    mul_nonneg q.property.1 (sub_nonneg.mpr hu)]

/-- Read the physical time inside a normalized bin. -/
def sparseProbeBridgeBinTime (u v : Time) (huv : u ≤ v) : C(Time, Time) :=
  ⟨fun q ↦ ⟨(1 - (q : ℝ)) * (u : ℝ) + (q : ℝ) * (v : ℝ),
      ⟨u.property.1.trans (sparseProbeBridgeBinTime_bounds u v huv q).1,
        (sparseProbeBridgeBinTime_bounds u v huv q).2.trans v.property.2⟩⟩,
    continuous_induced_rng.mpr (by fun_prop)⟩

/-- The complete bridge increment path on one bin, measured from its start. -/
def sparseProbeBridgeBinPath (u v : Time) (huv : u ≤ v) (ω : Noise) : C(Time, ℝ) :=
  (bridge ω).comp (sparseProbeBridgeBinTime u v huv) - ContinuousMap.const _ (bridge ω u)

theorem measurable_sparseProbeBridgeBinPath (u v : Time) (huv : u ≤ v) :
    Measurable (sparseProbeBridgeBinPath u v huv) := by
  let L := ContinuousMap.compCLM ℝ ℝ (sparseProbeBridgeBinTime u v huv)
  have hConst : Continuous (fun x : ℝ ↦ ContinuousMap.const Time x) :=
    ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
  exact (L.continuous.measurable.comp measurable_bridge).sub
    (hConst.measurable.comp ((continuous_eval_const u).measurable.comp measurable_bridge))

private theorem sparseProbe_bridgeBinResidual_covariance_fluctuation (s₀ s₁ t₀ t₁ u q v : Time)
    (θ : ℝ) (hU : u ≤ q) (hV : q ≤ v)
    (hq : (q : ℝ) = (1 - θ) * (u : ℝ) + θ * (v : ℝ))
    (hs₀ : s₀ ≤ u ∨ v ≤ s₀) (hs₁ : s₁ ≤ u ∨ v ≤ s₁)
    (ht₀ : t₀ ≤ u ∨ v ≤ t₀) (ht₁ : t₁ ≤ u ∨ v ≤ t₁) :
    cov[sparseProbeBridgeBinResidual s₀ s₁ t₀ t₁, sparseProbeScalarBridgeBinFluctuation u q v θ; law] = 0 := by
  let E := sparseProbeScalarBridgeBinFluctuation u q v θ
  let I := sparseProbeScalarBridgeIncrement
  let d := (s₁ : ℝ) - (s₀ : ℝ)
  let δ := (t₀ : ℝ) - (s₀ : ℝ)
  let a := sparseProbeBridgeBinRegressionOne d δ
  let b := sparseProbeBridgeBinRegressionTwo d δ
  have hG (t : Time) := (bridge_eval_law t).hasGaussianLaw.memLp_two
  have hE : MemLp E 2 law := ((hG q).sub ((hG u).const_mul (1 - θ))).sub ((hG v).const_mul θ)
  have hCov (s t : Time) (hs : s ≤ u ∨ v ≤ s) (ht : t ≤ u ∨ v ≤ t) : cov[I s t, E; law] = 0 := by
    rw [covariance_comm]
    change cov[E, fun ω ↦ bridge ω t - bridge ω s; law] = 0
    rw [covariance_fun_sub_right hE (hG t) (hG s),
      sparseProbe_bridgeBinFluctuation_covariance_eval_eq_zero u q v t hU hV θ hq ht,
      sparseProbe_bridgeBinFluctuation_covariance_eval_eq_zero u q v s hU hV θ hq hs, sub_zero]
  have hX : MemLp (I s₀ t₀) 2 law := sparseProbeScalarBridgeIncrement_memLp s₀ t₀
  have hA : MemLp (fun ω ↦ a * I s₀ s₁ ω) 2 law := (sparseProbeScalarBridgeIncrement_memLp s₀ s₁).const_mul a
  have hB : MemLp (fun ω ↦ b * I t₀ t₁ ω) 2 law := (sparseProbeScalarBridgeIncrement_memLp t₀ t₁).const_mul b
  change cov[(I s₀ t₀ - (fun p ↦ a * I s₀ s₁ p)) - (fun p ↦ b * I t₀ t₁ p), E; law] = 0
  rw [covariance_sub_left (hX.sub hA) hB hE, covariance_sub_left hX hA hE,
    covariance_const_mul_left, covariance_const_mul_left, hCov s₀ t₀ hs₀ ht₀, hCov s₀ s₁ hs₀ hs₁,
    hCov t₀ t₁ ht₀ ht₁]
  simp only [mul_zero, sub_zero]

private theorem sparseProbe_bridgeBinResidual_covariance_binPath (s₀ s₁ t₀ t₁ : Time)
    (hs : s₀ ≤ s₁) (hst : s₁ ≤ t₀) (ht : t₀ ≤ t₁)
    (hSize : (s₁ : ℝ) - (s₀ : ℝ) = (t₁ : ℝ) - (t₀ : ℝ))
    (hSmall : (s₁ : ℝ) - (s₀ : ℝ) < 1 / 2) (side : Bool) (θ : Time) :
    cov[sparseProbeBridgeBinResidual s₀ s₁ t₀ t₁,
      fun ω ↦ if side then sparseProbeBridgeBinPath s₀ s₁ hs ω θ else sparseProbeBridgeBinPath t₀ t₁ ht ω θ; law] = 0 := by
  let R := sparseProbeBridgeBinResidual s₀ s₁ t₀ t₁
  obtain ⟨hU, hV, _⟩ := sparseProbe_bridgeBinResidual_covariance s₀ s₁ t₀ t₁ hs hst ht hSize hSmall
  have hR : MemLp R 2 law := ((sparseProbe_bridgeBinResidual_jointGaussian s₀ s₁ t₀ t₁).fst.eval ()).memLp_two
  have hAux (u v : Time) (huv : u ≤ v) (hu₀ : s₀ ≤ u ∨ v ≤ s₀) (hu₁ : s₁ ≤ u ∨ v ≤ s₁)
      (hv₀ : t₀ ≤ u ∨ v ≤ t₀) (hv₁ : t₁ ≤ u ∨ v ≤ t₁)
      (hI : cov[R, sparseProbeScalarBridgeIncrement u v; law] = 0) :
      cov[R, fun ω ↦ sparseProbeBridgeBinPath u v huv ω θ; law] = 0 := by
    let q := sparseProbeBridgeBinTime u v huv θ
    let E := sparseProbeScalarBridgeBinFluctuation u q v θ
    have hq : (u : ℝ) ≤ q ∧ (q : ℝ) ≤ v := sparseProbeBridgeBinTime_bounds u v huv θ
    have hE := sparseProbe_bridgeBinResidual_covariance_fluctuation s₀ s₁ t₀ t₁ u q v θ hq.1 hq.2 rfl
      hu₀ hu₁ hv₀ hv₁
    have hEq : (fun ω ↦ sparseProbeBridgeBinPath u v huv ω θ) =
        fun ω ↦ E ω + (θ : ℝ) * sparseProbeScalarBridgeIncrement u v ω := by
      funext ω
      change bridge ω q - bridge ω u =
        bridge ω q - (1 - (θ : ℝ)) * bridge ω u - (θ : ℝ) * bridge ω v +
          (θ : ℝ) * (bridge ω v - bridge ω u)
      ring
    have hG (t : Time) := (bridge_eval_law t).hasGaussianLaw.memLp_two
    have hEL : MemLp E 2 law :=
      ((hG q).sub ((hG u).const_mul (1 - (θ : ℝ)))).sub ((hG v).const_mul (θ : ℝ))
    rw [hEq]
    change cov[R, E + (fun ω ↦ (θ : ℝ) * sparseProbeScalarBridgeIncrement u v ω); law] = 0
    rw [covariance_add_right hR hEL ((sparseProbeScalarBridgeIncrement_memLp u v).const_mul (θ : ℝ)),
      covariance_const_mul_right, hE, hI, mul_zero, add_zero]
  cases side
  · exact hAux t₀ t₁ ht (.inl (hs.trans hst)) (.inl hst) (.inl le_rfl) (.inr le_rfl) hV
  · exact hAux s₀ s₁ hs (.inl le_rfl) (.inr le_rfl) (.inr hst) (.inr (hst.trans ht)) hU

private theorem sparseProbe_bridgeBinProcess_jointGaussian (s₀ s₁ t₀ t₁ : Time) (hs : s₀ ≤ s₁) (ht : t₀ ≤ t₁) :
    IsGaussianProcess (Sum.elim (fun _ : Unit ↦ sparseProbeBridgeBinResidual s₀ s₁ t₀ t₁)
      (fun j : Bool × Time ↦ fun ω ↦ if j.1 then sparseProbeBridgeBinPath s₀ s₁ hs ω j.2
        else sparseProbeBridgeBinPath t₀ t₁ ht ω j.2)) law := by
  classical
  constructor
  intro I
  let ts : Fin 4 → Time := ![s₀, s₁, t₀, t₁]
  let loc : Fin 4 ⊕ I → Time := Sum.elim ts fun j ↦ j.val.elim (fun _ ↦ s₀)
    fun q ↦ if q.1 then sparseProbeBridgeBinTime s₀ s₁ hs q.2 else sparseProbeBridgeBinTime t₀ t₁ ht q.2
  let ev (i : Fin 4 ⊕ I) : (Fin 4 ⊕ I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let d := (s₁ : ℝ) - (s₀ : ℝ)
  let δ := (t₀ : ℝ) - (s₀ : ℝ)
  let R := ev (.inl 2) - ev (.inl 0) - sparseProbeBridgeBinRegressionOne d δ • (ev (.inl 1) - ev (.inl 0)) -
    sparseProbeBridgeBinRegressionTwo d δ • (ev (.inl 3) - ev (.inl 2))
  let L : (Fin 4 ⊕ I → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun j ↦ j.val.elim
    (fun _ ↦ R) (fun q ↦ ev (.inr j) - if q.1 then ev (.inl 0) else ev (.inl 2))
  convert (finite_bridge_gaussian loc).map_fun L using 1
  funext ω j
  rcases h : j.val with u | ⟨c, t⟩
  · simp [Finset.restrict, L, loc, R, ev, ts, h, sparseProbeBridgeBinResidual, sparseProbeScalarBridgeIncrement, d, δ]
  · cases c <;> simp [L, loc, ev, ts, h, sparseProbeBridgeBinPath]

set_option maxHeartbeats 1500000 in
/-- The same-arm regression residual is independent of the entire continuous
increment paths of both bins, including their endpoint increments. -/
theorem sparseProbe_bridgeBinResidual_indepFun_binPaths (s₀ s₁ t₀ t₁ : Time)
    (hs : s₀ ≤ s₁) (hst : s₁ ≤ t₀) (ht : t₀ ≤ t₁)
    (hSize : (s₁ : ℝ) - (s₀ : ℝ) = (t₁ : ℝ) - (t₀ : ℝ))
    (hSmall : (s₁ : ℝ) - (s₀ : ℝ) < 1 / 2) :
    IndepFun (sparseProbeBridgeBinResidual s₀ s₁ t₀ t₁)
      (fun ω ↦ (sparseProbeBridgeBinPath s₀ s₁ hs ω, sparseProbeBridgeBinPath t₀ t₁ ht ω)) law := by
  let read (q : Bool × Time → ℝ) := ((fun n : ℕ ↦ q (true, TopologicalSpace.denseSeq Time n)),
    fun n : ℕ ↦ q (false, TopologicalSpace.denseSeq Time n))
  have hMeas : Measurable read := (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have h := (sparseProbe_bridgeBinProcess_jointGaussian s₀ s₁ t₀ t₁ hs ht).indepFun_of_covariance_eq_zero
    (fun _ ↦ ((sparseProbe_bridgeBinResidual_jointGaussian s₀ s₁ t₀ t₁).fst.eval ()).aemeasurable)
    (fun j ↦ by
      rcases j with ⟨c, q⟩
      cases c
      · exact ((continuous_eval_const q).measurable.comp (measurable_sparseProbeBridgeBinPath t₀ t₁ ht)).aemeasurable
      · exact ((continuous_eval_const q).measurable.comp (measurable_sparseProbeBridgeBinPath s₀ s₁ hs)).aemeasurable)
    (fun (_ : Unit) j ↦ sparseProbe_bridgeBinResidual_covariance_binPath s₀ s₁ t₀ t₁ hs hst ht hSize hSmall j.1 j.2)
  have h' := h.comp (measurable_pi_apply ()) hMeas
  have h'' := h'.comp measurable_id (denseEval_embedding.measurable_invFun.prodMap denseEval_embedding.measurable_invFun)
  convert h'' using 1
  · rfl
  · funext ω
    apply Prod.ext <;> exact (denseEval_embedding.leftInverse_invFun _).symm

end
end BoseEinstein
