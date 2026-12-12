import BoseEinstein.ExchangeFillingHardSphereMarginal
import BoseEinstein.CuttingCanonicalEigenjets

/-! The kinetic spectral diagonal supplies actual bounded-interaction form columns. -/

namespace BoseEinstein

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

noncomputable section

open private boundedGradientJet boundedGradientJet_mem_formDomain
  from BoseEinstein.CuttingCanonicalEigenjets

set_option maxHeartbeats 900000 in
/-- A finite positive diagonal spectral moment gives a summable double
series over spectator and spectral labels. -/
theorem summable_localExchangeColumn_spectralEnergy {Y I J K : Type}
    [MeasurableSpace Y] [Countable I] {ν : Measure Y} [IsFiniteMeasure ν]
    (b : Box) (A : HilbertBasis I ℂ (ConfigurationL2 b)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 ((volume : Measure (Configuration b)).prod ν))
    (P : K → ConfigurationL2 b) (e : K → ℝ) (hE : ∀ k, 0 ≤ e k)
    (hDiag : Summable (fun k ↦ e k * (localExchangeOutputMarginal B f (localExchangeRankOne (P k))).re)) :
    let q (k : K) (j : J) := e k * ‖⟪P k, localExchangeOutputColumn f (B j)⟫_ℂ‖ ^ 2
    (∀ j, Summable (fun k ↦ q k j)) ∧ Summable (fun j ↦ ∑' k, q k j) := by
  intro q
  have hNorm := hasSum_localExchangeOutputColumn_norm_sq A B f
  have hNonneg (k : K) (j : J) : 0 ≤ q k j := mul_nonneg (hE k) (sq_nonneg _)
  have hRow (k : K) : Summable (q k) := by
    apply (hNorm.summable.mul_left (e k * ‖P k‖ ^ 2)).of_nonneg_of_le (hNonneg k)
    intro j
    have hInner : ‖⟪P k, localExchangeOutputColumn f (B j)⟫_ℂ‖ ≤
        ‖P k‖ * ‖localExchangeOutputColumn f (B j)‖ :=
      norm_inner_le_norm (P k) (localExchangeOutputColumn f (B j))
    have h := pow_le_pow_left₀ (norm_nonneg _) hInner 2
    exact (mul_le_mul_of_nonneg_left h (hE k)).trans_eq (by rw [mul_pow, mul_assoc])
  have hRowEq (k : K) : (∑' j, q k j) =
      e k * (localExchangeOutputMarginal B f (localExchangeRankOne (P k))).re := by
    rw [localExchangeOutputMarginal_rankOne A, ← tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [← inner_localExchangeOutputColumn]
  have hProduct : Summable (fun kj : K × J ↦ q kj.1 kj.2) :=
    (summable_prod_of_nonneg (fun kj : K × J ↦ hNonneg kj.1 kj.2)).2
      ⟨hRow, hDiag.congr fun k ↦ (hRowEq k).symm⟩
  have hSwap : Summable (fun jk : J × K ↦ q jk.2 jk.1) :=
    (Equiv.prodComm J K).summable_iff.mpr hProduct
  exact (summable_prod_of_nonneg (fun jk : J × K ↦ hNonneg jk.2 jk.1)).1 hSwap

private def boundedFormOfKineticDiagonal (b : Box) (w : BoundedRepulsion) (ψ : BosonicL2 b)
    (h : Summable (fun k ↦ occupationKineticEnergy b.side k * ‖(occupationBasis b).repr ψ k‖ ^ 2)) :
    hilbertFormDomain b (.bounded w) :=
  ⟨(hilbertJetEquiv b).symm (boundedGradientJet b ψ h),
    (mem_hilbertFormDomain b (.bounded w) _).2 (by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        boundedGradientJet_mem_formDomain b w ψ h)⟩

private theorem boundedFormOfKineticDiagonal_wave (b : Box) (w : BoundedRepulsion) (ψ : BosonicL2 b)
    (h : Summable (fun k ↦ occupationKineticEnergy b.side k * ‖(occupationBasis b).repr ψ k‖ ^ 2)) :
    formEmbedding b (.bounded w) (boundedFormOfKineticDiagonal b w ψ h) = ψ := by
  apply Subtype.ext
  rw [formEmbedding_val]
  change (hilbertJetEquiv b ((hilbertJetEquiv b).symm (boundedGradientJet b ψ h))).1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem boundedFormOfKineticDiagonal_norm_sq (b : Box) (w : BoundedRepulsion) (ψ : BosonicL2 b)
    (h : Summable (fun k ↦ occupationKineticEnergy b.side k * ‖(occupationBasis b).repr ψ k‖ ^ 2)) :
    ‖boundedFormOfKineticDiagonal b w ψ h‖ ^ 2 =
      ‖ψ‖ ^ 2 + ∑' k, occupationKineticEnergy b.side k * ‖(occupationBasis b).repr ψ k‖ ^ 2 := by
  let u := boundedFormOfKineticDiagonal b w ψ h
  have hW : formEmbedding b (.bounded w) u = ψ := boundedFormOfKineticDiagonal_wave b w ψ h
  have hKin := (formEmbedding_kinetic_hasSum b (.bounded w) u).tsum_eq
  rw [hW] at hKin
  have hWaveNorm : ‖(hilbertJetEquiv b u.val).1‖ ^ 2 = ‖ψ‖ ^ 2 :=
    congrArg (fun z : BosonicL2 b ↦ ‖z‖ ^ 2) hW
  change ‖u.val‖ ^ 2 = _
  rw [hilbertJet_norm_sq, hWaveNorm, hKin]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- For the bounded interaction the kinetic moment alone gives actual
square-summable form-domain columns of the position partial trace. -/
theorem exists_exchangeFillingBoundedFormColumns {Y I J : Type}
    [MeasurableSpace Y] [Countable I] {ν : Measure Y} [IsFiniteMeasure ν]
    (b : Box) (w : BoundedRepulsion)
    (A : HilbertBasis I ℂ (ConfigurationL2 b)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 ((volume : Measure (Configuration b)).prod ν))
    (hSym : ∀ j, IsBosonic b (localExchangeOutputColumn f (B j)))
    (hDiag : Summable (fun k : Occupation b.particles ↦ occupationKineticEnergy b.side k *
      (localExchangeOutputMarginal B f (localExchangeRankOne ((occupationBasis b) k).val)).re)) :
    ∃ u : J → hilbertFormDomain b (.bounded w),
      Summable (fun j ↦ ‖u j‖ ^ 2) ∧
      ∀ j, (formEmbedding b (.bounded w) (u j)).val = localExchangeOutputColumn f (B j) := by
  let U (j : J) : BosonicL2 b :=
    ⟨localExchangeOutputColumn f (B j), (mem_bosonicSubmodule b _).2 (hSym j)⟩
  let P (k : Occupation b.particles) := ((occupationBasis b) k).val
  let e (k : Occupation b.particles) := occupationKineticEnergy b.side k
  let q (k : Occupation b.particles) (j : J) := e k * ‖(occupationBasis b).repr (U j) k‖ ^ 2
  have hQ (k : Occupation b.particles) (j : J) :
      e k * ‖⟪P k, localExchangeOutputColumn f (B j)⟫_ℂ‖ ^ 2 = q k j := by
    change e k * ‖⟪P k, (U j).val⟫_ℂ‖ ^ 2 = e k * ‖(occupationBasis b).repr (U j) k‖ ^ 2
    rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner]
  have hRaw := summable_localExchangeColumn_spectralEnergy b A B f P e
    (occupationKineticEnergy_nonneg b.side) hDiag
  have hColumn (j : J) : Summable (fun k ↦ q k j) := (hRaw.1 j).congr (fun k ↦ hQ k j)
  have hSum : Summable (fun j ↦ ∑' k, q k j) :=
    hRaw.2.congr fun j ↦ tsum_congr (fun k ↦ hQ k j)
  let u (j : J) := boundedFormOfKineticDiagonal b w (U j) (hColumn j)
  have hNorm : HasSum (fun j ↦ ‖U j‖ ^ 2) (‖f‖ ^ 2) :=
    hasSum_localExchangeOutputColumn_norm_sq A B f
  refine ⟨u, (hNorm.summable.add hSum).congr (fun j ↦ ?_), fun j ↦ ?_⟩
  · exact (boundedFormOfKineticDiagonal_norm_sq b w (U j) (hColumn j)).symm
  · exact congrArg Subtype.val (boundedFormOfKineticDiagonal_wave b w (U j) (hColumn j))

set_option maxHeartbeats 1000000 in
/-- Smooth bosonic output slices with an integrable kinetic energy give
the actual bounded-interaction form lifts of their spectator columns. -/
theorem exists_exchangeFillingBoundedFormColumns_of_smooth {Y I J : Type}
    [MeasurableSpace Y] [Countable I] [Countable J] {ν : Measure Y} [IsFiniteMeasure ν]
    (b : Box) (w : BoundedRepulsion)
    (A : HilbertBasis I ℂ (ConfigurationL2 b)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (F : Configuration b × Y → ℂ) (hF : Measurable F) {M : ℝ} (hM : ∀ p, ‖F p‖ ≤ M)
    (g : Y → SmoothTest b (.bounded w)) (hg : ∀ X y, (g y).toFun X = F (X, y))
    (hSym : ∀ y (σ : Equiv.Perm (Fin b.particles)) X,
      (g y).toFun (relabelConfiguration b σ X) = (g y).toFun X)
    (hInt : Integrable (fun y ↦ ∑ p, ‖(g y).jet.2 p‖ ^ 2) ν) :
    let hLp : MemLp F 2 ((volume : Measure (Configuration b)).prod ν) :=
      MemLp.of_bound hF.aestronglyMeasurable M (Filter.Eventually.of_forall hM)
    ∃ u : J → hilbertFormDomain b (.bounded w),
      Summable (fun j ↦ ‖u j‖ ^ 2) ∧
      ∀ j, (formEmbedding b (.bounded w) (u j)).val = localExchangeOutputColumn (hLp.toLp F) (B j) := by
  intro hLp
  let f := hLp.toLp F
  let _ : Countable (Occupation b.particles) := (assignmentOccupation_surjective b.particles).countable
  let P (k : Occupation b.particles) := ((occupationBasis b) k).val
  have hBos (j : J) : IsBosonic b (localExchangeOutputColumn f (B j)) := by
    apply isBosonic_localExchangeOutputColumn
    intro σ
    let hR := (measurePreserving_relabelConfiguration b σ).prod (MeasurePreserving.id ν)
    filter_upwards [hLp.coeFn_toLp, hR.quasiMeasurePreserving.ae hLp.coeFn_toLp] with p hp hσ
    change f (relabelConfiguration b σ p.1, p.2) = F (relabelConfiguration b σ p.1, p.2) at hσ
    change f p = F p at hp
    rw [hσ, hp, ← hg (relabelConfiguration b σ p.1) p.2, ← hg p.1 p.2, hSym]
  refine exists_exchangeFillingBoundedFormColumns b w A B f hBos ?_
  refine (hasSum_localExchangeOutputMarginal_energy A B P (occupationKineticEnergy b.side)
    (occupationKineticEnergy_nonneg b.side) hF hM hInt (fun y ↦ ?_)).summable
  let u := (g y).toBosonicFormTrial (hSym y)
  have hJet : hilbertJetEquiv b u.val = (g y).jet :=
    (hilbertJetEquiv b).apply_symm_apply _
  have hWave : (formEmbedding b (.bounded w) u).val = (g y).jet.1 :=
    congrArg Prod.fst hJet
  have hCoeff (k : Occupation b.particles) :
      (occupationBasis b).repr (formEmbedding b (.bounded w) u) k =
        cutSliceCoefficient volume F (P k) y := by
    rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner, hWave, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(g y).memLp.coeFn_toLp] with X hX
    change (g y).jet.1 X = (g y).toFun X at hX
    change ⟪P k X, (g y).jet.1 X⟫_ℂ = conj (P k X) * F (X, y)
    rw [hX, hg, RCLike.inner_apply, mul_comm]
  simpa only [hCoeff, hJet] using formEmbedding_kinetic_hasSum b (.bounded w) u

end
end BoseEinstein
