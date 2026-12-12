import BoseEinstein.LocalExchangeOutputMarginalTests
import BoseEinstein.IdealAnnulusSmoothTrials
import BoseEinstein.VacancyHeatJensen

/-!
# Hard-sphere form and energy of an exchange marginal

The physical partial trace inherits collision exclusion from the joint
output wave. Smooth permutation-invariant slices with allowed support
give the actual Dirichlet energy of the same partial trace.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

/-- Tracing out a spectator leaves the same pointwise exclusion on each
column of the marginal. -/
theorem ae_localExchangeOutputColumn_zero_on_forbidden (b : Box) (a : ℝ)
    (f : Lp ℂ 2 ((volume : Measure (Configuration b)).prod ν))
    (v : Lp ℂ 2 ν)
    (hf : ∀ᵐ p ∂((volume : Measure (Configuration b)).prod ν),
      p.1 ∉ hardSphereDomain b a → f p = 0) :
    ∀ᵐ X ∂(volume : Measure (Configuration b)),
      X ∉ hardSphereDomain b a → localExchangeOutputColumn f v X = 0 := by
  filter_upwards [localExchangeOutputColumn_ae f v, Measure.ae_ae_of_ae_prod hf] with X hX hSlice hBad
  rw [hX]
  refine (integral_congr_ae ?_).trans (integral_zero Y ℂ)
  filter_upwards [hSlice] with y hy
  simp only [hy hBad, mul_zero]

/-- An actual spectator column belongs to the physical hard-sphere
Hilbert space whenever the joint wave has the required support and the
column is bosonic. -/
def localExchangeHardSphereOutputColumn (b : Box) (a : ℝ)
    (f : Lp ℂ 2 ((volume : Measure (Configuration b)).prod ν))
    (v : Lp ℂ 2 ν)
    (hf : ∀ᵐ p ∂((volume : Measure (Configuration b)).prod ν),
      p.1 ∉ hardSphereDomain b a → f p = 0)
    (hSym : IsBosonic b (localExchangeOutputColumn f v)) : HardSphereL2 b a :=
  ⟨⟨localExchangeOutputColumn f v, (mem_bosonicSubmodule b _).2 hSym⟩,
    (mem_hardSphereSubmodule b a _).2 (ae_localExchangeOutputColumn_zero_on_forbidden b a f v hf)⟩

/-- Permutation invariance of the living coordinates in the joint wave
passes to the actual spectator column. -/
theorem isBosonic_localExchangeOutputColumn (b : Box)
    (f : Lp ℂ 2 ((volume : Measure (Configuration b)).prod ν)) (v : Lp ℂ 2 ν)
    (hSym : ∀ σ : Equiv.Perm (Fin b.particles),
      ∀ᵐ p ∂((volume : Measure (Configuration b)).prod ν),
        f (relabelConfiguration b σ p.1, p.2) = f p) :
    IsBosonic b (localExchangeOutputColumn f v) := by
  intro σ
  have hRelabel := (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving
  have hColumn := localExchangeOutputColumn_ae f v
  filter_upwards [hColumn, hColumn.comp_tendsto hRelabel.tendsto_ae,
    Measure.ae_ae_of_ae_prod (hSym σ)] with X hX hσX hSlice
  rw [← funext (relabelConfiguration_apply b σ X)]
  change localExchangeOutputColumn f v (relabelConfiguration b σ X) = localExchangeOutputColumn f v X
  simp only [Function.comp_apply] at hσX
  rw [hσX, hX]
  apply integral_congr_ae
  filter_upwards [hSlice] with y hy
  rw [hy]

set_option maxHeartbeats 1000000 in
/-- The hard-sphere spectral energy of the reduced state is the integral
of the Dirichlet energy of its output slices. Each slice is supplied as
its actual smooth core test. -/
theorem hasSum_localExchangeOutputMarginal_hardSphereEnergy {I J : Type*} [Countable I] [Countable J]
    (b : Box) (a : {a : ℝ // 0 < a})
    (A : HilbertBasis I ℂ (ConfigurationL2 b)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (F : Configuration b × Y → ℂ) (hF : Measurable F) {M : ℝ} (hM : ∀ p, ‖F p‖ ≤ M)
    (g : Y → SmoothTest b (.hardSphere a)) (hg : ∀ X y, (g y).toFun X = F (X, y))
    (hSym : ∀ y (σ : Equiv.Perm (Fin b.particles)) X,
      (g y).toFun (relabelConfiguration b σ X) = (g y).toFun X)
    (hInt : Integrable (fun y ↦ quadraticEnergy b (.hardSphere a) (g y).jet) ν) :
    HasSum (fun i : HardSphereEigenIndex b a ↦ hardSphereEigenenergy b a i *
      (localExchangeOutputMarginal B
        ((MemLp.of_bound hF.aestronglyMeasurable M (Eventually.of_forall hM) :
          MemLp F 2 ((volume : Measure (Configuration b)).prod ν)).toLp F)
        (localExchangeRankOne (hardSphereEigenvector b a i).val)).re)
      (∫ y, quadraticEnergy b (.hardSphere a) (g y).jet ∂ν) := by
  let U (i : HardSphereEigenIndex b a) : ConfigurationL2 b := (hardSphereEigenvector b a i).val
  have : Countable (HardSphereEigenIndex b a) := by
    let T : Temperature := ⟨1, zero_lt_one⟩
    let w := boltzmannWeight (hardSphereEigenenergy b a) T
    have hw : Summable w := (hardSphereBoltzmannTrace b a T).1
    apply Set.countable_univ_iff.mp
    have hSupport : Function.support w = Set.univ :=
      Set.eq_univ_of_forall fun i ↦ (boltzmannWeight_pos _ T i).ne'
    rw [← hSupport]
    exact hw.countable_support
  refine hasSum_localExchangeOutputMarginal_energy A B U (hardSphereEigenenergy b a)
    (hardSphereEigenenergy_nonneg b a) hF hM hInt (fun y ↦ ?_)
  let u := (g y).toBosonicFormTrial (hSym y)
  have hJet : hilbertJetEquiv b u.val = (g y).jet :=
    (hilbertJetEquiv b).apply_symm_apply _
  have hWave : (hardSphereFormEmbedding b a u).val.val = (g y).jet.1 :=
    congrArg Prod.fst hJet
  have hCoeff (i : HardSphereEigenIndex b a) :
      (hardSphereEigenbasis b a).repr (hardSphereFormEmbedding b a u) i =
        cutSliceCoefficient volume F (U i) y := by
    rw [HilbertBasis.repr_apply_apply, Submodule.coe_inner, Submodule.coe_inner, hWave,
      L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(g y).memLp.coeFn_toLp] with X hX
    change (g y).jet.1 X = (g y).toFun X at hX
    change ⟪U i X, (g y).jet.1 X⟫_ℂ = conj (U i X) * F (X, y)
    rw [hX, hg, RCLike.inner_apply, mul_comm]
  simpa only [hCoeff, hJet] using hardSphereEigenbasis_energy_hasSum b a u

end
end BoseEinstein
