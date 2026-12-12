import BoseEinstein.FormCompact
import BoseEinstein.SmoothCutoff
import BoseEinstein.BosonicInteraction

/-!
# The bounded-potential gradient form

Fourier partial sums approximate every wavefunction and gradient in
the graph norm. This identifies the bounded-potential form domain and
its quadratic energy with their Fourier and multiplication expressions.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

noncomputable section

private def waveTest (b : Box) (v : BoundedRepulsion) (k : ModeAssignment b.particles) :
    SmoothTest b (.bounded v) :=
  SmoothTest.ofContDiff b (.bounded v) (configurationWave b k)
    (contDiff_configurationWave_lift b k) (Set.subset_univ _)

private theorem waveTest_jet (b : Box) (v : BoundedRepulsion) (k : ModeAssignment b.particles) :
    (waveTest b v k).jet = (configurationFourierBasis b k, fun p ↦
      kineticFactor b k p • configurationFourierBasis b k) := by
  let f := waveTest b v k
  apply Prod.ext
  · apply Lp.ext
    exact f.memLp.coeFn_toLp.trans (configurationFourierBasis_ae_eq b k).symm
  · funext p
    apply Lp.ext
    have hl := (f.partial_memLp p).coeFn_toLp
    filter_upwards [hl, Lp.coeFn_smul (kineticFactor b k p) (configurationFourierBasis b k),
      configurationFourierBasis_ae_eq b k] with X hX hsmul hwave
    change f.jet.2 p X = (kineticFactor b k p • configurationFourierBasis b k) X
    change f.jet.2 p X = coordinateDerivative b (configurationWave b k) p X at hX
    rw [hX, hsmul, coordinateDerivative_configurationWave, Pi.smul_apply, hwave, smul_eq_mul]

theorem mem_formDomain_bounded_iff (b : Box) (v : BoundedRepulsion) (u : Jet b) :
    u ∈ formDomain b (.bounded v) ↔ HasFourierGradient b u ∧ IsBosonic b u.1 := by
  constructor
  · intro hu
    exact ⟨hasFourierGradient_of_mem_formDomain b (.bounded v) hu, hu.2⟩
  · rintro ⟨hu, hbos⟩
    refine ⟨?_, hbos⟩
    let B := configurationFourierBasis b
    let term (k : ModeAssignment b.particles) : Jet b :=
      B.repr u.1 k • (waveTest b v k).jet
    have hfst : HasSum (fun k ↦ (term k).1) u.1 := by
      refine (B.hasSum_repr u.1).congr_fun (fun k ↦ ?_)
      change (B.repr u.1 k • (waveTest b v k).jet).1 = _
      rw [waveTest_jet]
      rfl
    have hsnd : HasSum (fun k ↦ (term k).2) u.2 := Pi.hasSum.2 fun p ↦ by
      refine (B.hasSum_repr (u.2 p)).congr_fun (fun k ↦ ?_)
      change (B.repr u.1 k • (waveTest b v k).jet).2 p = _
      rw [waveTest_jet]
      change B.repr u.1 k • (kineticFactor b k p • B k) = B.repr (u.2 p) k • B k
      rw [hu p k, smul_smul, mul_comm]
    have hs : HasSum term u := (hfst.prodMk hsnd)
    apply mem_closure_of_tendsto hs
    exact Eventually.of_forall fun s ↦ (smoothJetSubmodule b (.bounded v)).sum_mem (fun k _ ↦
      (smoothJetSubmodule b (.bounded v)).smul_mem (B.repr u.1 k) ⟨waveTest b v k, rfl⟩)

theorem quadraticEnergy_eq_fourier_pairing (b : Box) (v : Interaction) (u : hilbertFormDomain b v) :
    quadraticEnergy b v (hilbertJetEquiv b u.val) =
      (∑' n, occupationKineticEnergy b.side n * ‖(occupationBasis b).repr (formEmbedding b v u) n‖ ^ 2) +
        (⟪formEmbedding b v u, bosonicPairOperator b v (formEmbedding b v u)⟫_ℂ).re := by
  rw [quadraticEnergy, (formEmbedding_kinetic_hasSum b v u).tsum_eq]
  congr 1
  change _ = (⟪(formEmbedding b v u).val, pairInteractionOperator b v (formEmbedding b v u).val⟫_ℂ).re
  rw [pairInteractionOperator_inner_re, formEmbedding_val]

end
end BoseEinstein
