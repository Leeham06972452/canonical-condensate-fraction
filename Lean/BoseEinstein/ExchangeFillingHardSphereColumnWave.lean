import BoseEinstein.ExchangeFillingHardSphereMarginal
import BoseEinstein.StaticProbeHardSphereForm

/-!
# Recovering actual hard-sphere form-domain columns

The positive diagonal energy of a partial trace is a sum of the
spectral energies of the original spectator columns. Finiteness of
that diagonal energy therefore gives actual form-domain lifts and
square summability in the form norm.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

open private mem_range_compactFormEmbedding_of_summable_energy
  from BoseEinstein.StaticProbeHardSphereForm

set_option maxHeartbeats 1600000 in
/-- An actual hard-sphere output marginal whose diagonal energy is
summable has square-summable spectator columns in the physical form
domain. The lifts embed to the original complex column amplitudes. -/
theorem exists_exchangeFillingHardSphereFormColumns {Y I J : Type}
    [MeasurableSpace Y] [Countable I] {ν : Measure Y} [IsFiniteMeasure ν]
    (b : Box) (a : {a : ℝ // 0 < a})
    (A : HilbertBasis I ℂ (ConfigurationL2 b)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 ((volume : Measure (Configuration b)).prod ν))
    (hSupp : ∀ᵐ p ∂((volume : Measure (Configuration b)).prod ν),
      p.1 ∉ hardSphereDomain b a.val → f p = 0)
    (hSym : ∀ j, IsBosonic b (localExchangeOutputColumn f (B j)))
    (hDiag : Summable (fun k : HardSphereEigenIndex b a ↦ hardSphereEigenenergy b a k *
      (localExchangeOutputMarginal B f (localExchangeRankOne (hardSphereEigenvector b a k).val)).re)) :
    ∃ u : J → hilbertFormDomain b (.hardSphere a),
      Summable (fun j ↦ ‖u j‖ ^ 2) ∧
      ∀ j, (formEmbedding b (.hardSphere a) (u j)).val = localExchangeOutputColumn f (B j) := by
  let K := HardSphereEigenIndex b a
  let U (j : J) := localExchangeHardSphereOutputColumn b a.val f (B j) hSupp (hSym j)
  let P (k : K) := (hardSphereEigenvector b a k).val
  let e (k : K) := hardSphereEigenenergy b a k
  let E := hardSphereEigenbasis b a
  let q (k : K) (j : J) := e k * ‖E.repr (U j) k‖ ^ 2
  have hNonneg (k : K) (j : J) : 0 ≤ q k j :=
    mul_nonneg (hardSphereEigenenergy_nonneg b a k) (sq_nonneg _)
  have hCoeff (k : K) (j : J) :
      E.repr (U j) k = ⟪cutProductL2 (P k) (B j), f⟫_ℂ := by
    rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner, Submodule.coe_inner, ← inner_localExchangeOutputColumn]
    rfl
  have hNorm : HasSum (fun j ↦ ‖U j‖ ^ 2) (‖f‖ ^ 2) :=
    hasSum_localExchangeOutputColumn_norm_sq A B f
  have hRow (k : K) : Summable (q k) := by
    apply (hNorm.summable.mul_left (e k)).of_nonneg_of_le (hNonneg k)
    intro j
    have h : ‖E.repr (U j) k‖ ≤ ‖U j‖ := by
      rw [HilbertBasis.repr_apply_apply]
      exact (norm_inner_le_norm (E k) (U j)).trans_eq (by rw [E.orthonormal.norm_eq_one, one_mul])
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (hardSphereEigenenergy_nonneg b a k)
  have hRowEq (k : K) : (∑' j, q k j) =
      e k * (localExchangeOutputMarginal B f (localExchangeRankOne (P k))).re := by
    rw [localExchangeOutputMarginal_rankOne A, ← tsum_mul_left]
    exact tsum_congr fun j ↦ by
      change e k * ‖E.repr (U j) k‖ ^ 2 = _
      rw [hCoeff]
  have hProduct : Summable (fun kj : K × J ↦ q kj.1 kj.2) :=
    (summable_prod_of_nonneg (fun kj : K × J ↦ hNonneg kj.1 kj.2)).2
      ⟨hRow, hDiag.congr (fun k ↦ (hRowEq k).symm)⟩
  have hSwap : Summable (fun jk : J × K ↦ q jk.2 jk.1) :=
    (Equiv.prodComm J K).summable_iff.mpr hProduct
  obtain ⟨hColumn, hEnergySum⟩ :=
    (summable_prod_of_nonneg (fun jk : J × K ↦ hNonneg jk.2 jk.1)).1 hSwap
  let Jform := hardSphereFormEmbedding b a
  have hRange (j : J) : U j ∈ Set.range Jform :=
    mem_range_compactFormEmbedding_of_summable_energy Jform
      (isCompactOperator_hardSphereFormEmbedding b a) (denseRange_hardSphereFormEmbedding b a)
      (hardSphereFormEmbedding_injective b a) (U j) (hColumn j)
  let u (j : J) := (hRange j).choose
  have hLift (j : J) : Jform (u j) = U j := (hRange j).choose_spec
  have hEnergy (j : J) : (∑' k, q k j) = ‖u j‖ ^ 2 - ‖U j‖ ^ 2 := by
    have h := (compactFormBasis_energy_hasSum Jform (isCompactOperator_hardSphereFormEmbedding b a)
      (denseRange_hardSphereFormEmbedding b a) (hardSphereFormEmbedding_injective b a) (u j)).tsum_eq
    change (∑' k, e k * ‖E.repr (Jform (u j)) k‖ ^ 2) = ‖u j‖ ^ 2 - ‖Jform (u j)‖ ^ 2 at h
    rw [hLift] at h
    exact h
  refine ⟨u, (hEnergySum.add hNorm.summable).congr (fun j ↦ ?_), fun j ↦ ?_⟩
  · show (∑' k, q k j) + ‖U j‖ ^ 2 = ‖u j‖ ^ 2
    linarith only [hEnergy j]
  · exact congrArg (fun w : HardSphereL2 b a.val ↦ w.val.val) (hLift j)

/-- Smooth bosonic output slices of integrable Dirichlet energy give the
actual form lifts of every spectator-basis column. -/
theorem exists_exchangeFillingHardSphereFormColumns_of_smooth {Y I J : Type}
    [MeasurableSpace Y] [Countable I] [Countable J] {ν : Measure Y} [IsFiniteMeasure ν]
    (b : Box) (a : {a : ℝ // 0 < a})
    (A : HilbertBasis I ℂ (ConfigurationL2 b)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (F : Configuration b × Y → ℂ) (hF : Measurable F) {M : ℝ} (hM : ∀ p, ‖F p‖ ≤ M)
    (g : Y → SmoothTest b (.hardSphere a)) (hg : ∀ X y, (g y).toFun X = F (X, y))
    (hSym : ∀ y (σ : Equiv.Perm (Fin b.particles)) X,
      (g y).toFun (relabelConfiguration b σ X) = (g y).toFun X)
    (hInt : Integrable (fun y ↦ quadraticEnergy b (.hardSphere a) (g y).jet) ν) :
    let hLp : MemLp F 2 ((volume : Measure (Configuration b)).prod ν) :=
      MemLp.of_bound hF.aestronglyMeasurable M (Eventually.of_forall hM)
    ∃ u : J → hilbertFormDomain b (.hardSphere a),
      Summable (fun j ↦ ‖u j‖ ^ 2) ∧
      ∀ j, (formEmbedding b (.hardSphere a) (u j)).val = localExchangeOutputColumn (hLp.toLp F) (B j) := by
  intro hLp
  let f := hLp.toLp F
  have hSupport : ∀ᵐ p ∂((volume : Measure (Configuration b)).prod ν),
      p.1 ∉ hardSphereDomain b a.val → f p = 0 := by
    filter_upwards [hLp.coeFn_toLp] with p hp hBad
    have hT : p.1 ∉ tsupport (g p.2).toFun := fun hs ↦ hBad ((g p.2).support_allowed hs)
    change f p = F p at hp
    rw [hp, ← hg p.1 p.2]
    exact image_eq_zero_of_notMem_tsupport hT
  have hBos (j : J) : IsBosonic b (localExchangeOutputColumn f (B j)) := by
    apply isBosonic_localExchangeOutputColumn
    intro σ
    let hR := (measurePreserving_relabelConfiguration b σ).prod (MeasurePreserving.id ν)
    filter_upwards [hLp.coeFn_toLp, hR.quasiMeasurePreserving.ae hLp.coeFn_toLp] with p hp hσ
    change f (relabelConfiguration b σ p.1, p.2) = F (relabelConfiguration b σ p.1, p.2) at hσ
    change f p = F p at hp
    rw [hσ, hp, ← hg (relabelConfiguration b σ p.1) p.2, ← hg p.1 p.2, hSym]
  exact exists_exchangeFillingHardSphereFormColumns b a A B f hSupport hBos
    (hasSum_localExchangeOutputMarginal_hardSphereEnergy b a A B F hF hM g hg hSym hInt).summable

end
end BoseEinstein
