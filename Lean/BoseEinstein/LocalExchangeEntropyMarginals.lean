import BoseEinstein.LocalExchangeEntropy
import BoseEinstein.LocalFockRestriction

/-!
# Partial-trace weights in the exchange entropy balance

Each output weight is the rank-one expectation of the corresponding
reduced state. Reindexing the joint basis puts each species in turn on
the kept factor of the occupation-coordinate partial trace.
-/

namespace BoseEinstein

open scoped ENNReal InnerProductSpace

noncomputable section

private theorem hasSum_exchangeWave_norm_sq {S : Type*} (x : OccupationAmplitudes S) :
    HasSum (fun i ↦ ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private def exchangeReindexWave {S Ω : Type*} (e : S ≃ Ω) (x : OccupationAmplitudes Ω) :
    OccupationAmplitudes S :=
  ⟨fun i ↦ x (e i), by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_def] using
      (hasSum_exchangeWave_norm_sq x).summable.comp_injective e.injective⟩

@[simp] private theorem exchangeReindexWave_apply {S Ω : Type*} (e : S ≃ Ω)
    (x : OccupationAmplitudes Ω) (i : S) : exchangeReindexWave e x i = x (e i) := rfl

private theorem norm_exchangeReindexWave {S Ω : Type*} (e : S ≃ Ω)
    (x : OccupationAmplitudes Ω) : ‖exchangeReindexWave e x‖ = ‖x‖ := by
  have h := (hasSum_exchangeWave_norm_sq (exchangeReindexWave e x)).unique
    (e.hasSum_iff.mpr (hasSum_exchangeWave_norm_sq x))
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp h

private def exchangeOccupationProjector {I : Type*} (i : I) :
    OccupationAmplitudes I →L[ℂ] OccupationAmplitudes I := by
  classical
  let u : OccupationAmplitudes I := lp.single 2 i 1
  exact (innerSL ℂ u).smulRight u

private theorem inner_exchangeOccupationProjector {I : Type*} (i : I) (x : OccupationAmplitudes I) :
    ⟪x, exchangeOccupationProjector i x⟫_ℂ = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let u : OccupationAmplitudes I := lp.single 2 i 1
  have hu : ⟪u, x⟫_ℂ = x i := by
    simpa only [u, RCLike.inner_apply, map_one, mul_one] using
      (lp.inner_single_left (𝕜 := ℂ) i (1 : ℂ) x)
  change ⟪x, ((innerSL ℂ u).smulRight u) x⟫_ℂ = _
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
    ← inner_conj_symm x u, hu]
  exact (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _))

private theorem occupationReducedExpectation_exchangeProjector {I J : Type*}
    (x : OccupationAmplitudes (I × J)) (i : I) :
    occupationReducedExpectation x (exchangeOccupationProjector i) =
      ((∑' j, ‖x (i, j)‖ ^ 2 : ℝ) : ℂ) := by
  rw [occupationReducedExpectation_apply]
  simp_rw [inner_exchangeOccupationProjector, occupationWaveSlice_apply]
  exact (Complex.ofRealCLM.map_tsum
    ((hasSum_exchangeWave_norm_sq x).summable.comp_injective
      (fun _ _ h ↦ congrArg Prod.snd h))).symm

/-- One reduced spectral weight measured by its coordinate projector.
The equivalence puts a chosen species first, followed by its spectators. -/
def localExchangeMarginalWeight {S Ω I J H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : HilbertBasis Ω ℂ H) (ψ : S → H) (p : S → ℝ)
    (e : I × J ≃ Ω) (i : I) : ℝ :=
  (restrictOccupationExpectation
    (mixedLocalExpectation p (fun k ↦ exchangeReindexWave e (B.repr (ψ k))))
    (exchangeOccupationProjector i)).re

set_option maxHeartbeats 850000 in
/-- Partial trace sums the measured weights over the spectator labels
and preserves the total mass of a normalized spectral mixture. -/
theorem hasSum_localExchangeMarginalWeight {S Ω I J H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : HilbertBasis Ω ℂ H) (ψ : S → H) (hψ : ∀ k, ‖ψ k‖ = 1)
    (p : S → ℝ) (hp : ∀ k, 0 ≤ p k) (hP : HasSum p 1) (e : I × J ≃ Ω) :
    (∀ i, HasSum (fun j ↦ spectralBasisWeights B ψ p (e (i, j)))
        (localExchangeMarginalWeight B ψ p e i)) ∧
      HasSum (localExchangeMarginalWeight B ψ p e) 1 := by
  let x (k : S) := exchangeReindexWave e (B.repr (ψ k))
  have hx (k : S) : ‖x k‖ = 1 := by
    dsimp only [x]
    rw [norm_exchangeReindexWave, B.repr.norm_map, hψ k]
  let f (a : S × (I × J)) := p a.1 * ‖x a.1 a.2‖ ^ 2
  have hRow (k : S) : HasSum (fun a ↦ f (k, a)) (p k) := by
    simpa only [f, hx k, one_pow, mul_one] using
      (hasSum_exchangeWave_norm_sq (x k)).mul_left (p k)
  have hf : Summable f := (summable_prod_of_nonneg
    (show ∀ a, 0 ≤ f a from fun a ↦ mul_nonneg (hp a.1) (sq_nonneg _))).2
    ⟨fun k ↦ (hRow k).summable, hP.summable.congr (fun k ↦ (hRow k).tsum_eq.symm)⟩
  have hF : HasSum f 1 := ((hf.hasSum.prod_fiberwise hRow).unique hP) ▸ hf.hasSum
  have hAll : HasSum (fun a : I × J ↦ spectralBasisWeights B ψ p (e a)) 1 :=
    ((Equiv.prodComm (I × J) S).hasSum_iff.mpr hF).prod_fiberwise
      (fun a ↦ (hf.comp_injective (fun _ _ h ↦ congrArg Prod.fst h)).hasSum)
  have hFiber (i : I) : HasSum (fun j ↦ spectralBasisWeights B ψ p (e (i, j)))
      (localExchangeMarginalWeight B ψ p e i) := by
    let g (a : S × J) := f (a.1, i, a.2)
    have hg : Summable g := hf.comp_injective (fun a b h ↦ Prod.ext
      (congrArg (fun q : S × (I × J) ↦ q.1) h)
      (congrArg (fun q : S × (I × J) ↦ q.2.2) h))
    have hSpectator (k : S) :
        HasSum (fun j ↦ g (k, j)) (p k * (∑' j, ‖x k (i, j)‖ ^ 2)) :=
      (((hasSum_exchangeWave_norm_sq (x k)).summable.comp_injective
        (fun _ _ h ↦ congrArg Prod.snd h)).hasSum).mul_left (p k)
    have hK := hg.hasSum.prod_fiberwise hSpectator
    have hW : localExchangeMarginalWeight B ψ p e i = ∑' a, g a := by
      unfold localExchangeMarginalWeight
      rw [restrictOccupationExpectation_mixed_apply p x hp hP.summable (fun k ↦ (hx k).le)]
      simp_rw [occupationReducedExpectation_exchangeProjector, ← Complex.ofReal_mul]
      exact (Complex.reCLM.map_tsum (hK.mapL Complex.ofRealCLM).summable).trans hK.tsum_eq
    rw [hW]
    exact ((Equiv.prodComm J S).hasSum_iff.mpr hg.hasSum).prod_fiberwise
      (fun j ↦ (hg.comp_injective (fun _ _ h ↦ congrArg Prod.fst h)).hasSum)
  exact ⟨hFiber, hAll.prod_fiberwise hFiber⟩

/-- Choose the retained auxiliary species as the kept coordinate of the
partial trace. -/
def localExchangeAuxTraceIndex (I J D : Type*) : J × (I × D) ≃ I × (J × D) where
  toFun a := (a.2.1, a.1, a.2.2)
  invFun a := (a.2.1, a.1, a.2.2)
  left_inv a := by cases a with | mk i b => cases b; rfl
  right_inv a := by cases a with | mk i b => cases b; rfl

/-- Choose the discarded species as the kept coordinate of the partial trace. -/
def localExchangeDiscardTraceIndex (I J D : Type*) : D × (I × J) ≃ I × (J × D) where
  toFun a := (a.2.1, a.2.2, a.1)
  invFun a := (a.2.2, a.1, a.2.1)
  left_inv a := by cases a with | mk i b => cases b; rfl
  right_inv a := by cases a with | mk i b => cases b; rfl

set_option maxHeartbeats 850000 in
/-- The entropy comparison for the three partial traces of the screened
and rotated product state. The basis can use dependent number-sector
indices in each factor. When the bases diagonalize the reduced blocks,
these weights are the spectra of the number-dephased output states. -/
theorem localExchangeEntropy_balance_partialTraces {K L I J D H G H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (screen : H →ₗᵢ[ℂ] G) (rotate : G →ₗᵢ[ℂ] H')
    (B : HilbertBasis (I × (J × D)) ℂ H')
    (ψ : K × L → H) (hψ : Orthonormal ℂ ψ)
    (p : K → ℝ) (u : L → ℝ) (hp : ∀ k, 0 ≤ p k) (hu : ∀ l, 0 ≤ u l)
    (hP : HasSum p 1) (hU : HasSum u 1)
    (hSp : Summable (fun k ↦ Real.negMulLog (p k)))
    (hSu : Summable (fun l ↦ Real.negMulLog (u l))) :
    let ψ' := rotate ∘ screen ∘ ψ
    let p' : K × L → ℝ := fun a ↦ p a.1 * u a.2
    let q := localExchangeMarginalWeight B ψ' p' (Equiv.refl _)
    let r := localExchangeMarginalWeight B ψ' p' (localExchangeAuxTraceIndex I J D)
    let s := localExchangeMarginalWeight B ψ' p' (localExchangeDiscardTraceIndex I J D)
    Summable (fun i ↦ Real.negMulLog (q i)) →
    Summable (fun j ↦ Real.negMulLog (r j)) →
    Summable (fun d ↦ Real.negMulLog (s d)) →
    (∑' k, Real.negMulLog (p k)) + (∑' l, Real.negMulLog (u l)) ≤
      (∑' i, Real.negMulLog (q i)) + (∑' j, Real.negMulLog (r j)) +
        (∑' d, Real.negMulLog (s d)) := by
  intro ψ' p' q r s hSq hSr hSd
  have hOrtho : Orthonormal ℂ ψ' :=
    rotate.orthonormal_comp_iff.mpr (screen.orthonormal_comp_iff.mpr hψ)
  have hp' (a : K × L) : 0 ≤ p' a := mul_nonneg (hp a.1) (hu a.2)
  have hP' := localExchangeInputWeight_hasSum hp hu hP hU
  have hPhys := hasSum_localExchangeMarginalWeight B ψ' hOrtho.norm_eq_one p' hp' hP' (Equiv.refl _)
  have hAux := hasSum_localExchangeMarginalWeight B ψ' hOrtho.norm_eq_one p' hp' hP'
    (localExchangeAuxTraceIndex I J D)
  have hDiscard := hasSum_localExchangeMarginalWeight B ψ' hOrtho.norm_eq_one p' hp' hP'
    (localExchangeDiscardTraceIndex I J D)
  exact localExchangeEntropy_balance screen rotate B ψ hψ p u hp hu hP hU hSp hSu
    q r s hPhys.2 hAux.2 hDiscard.2 hSq hSr hSd hPhys.1 hAux.1 hDiscard.1

end
end BoseEinstein
