import BoseEinstein.IdealAnnulusPhysicalCellTrace

/-!
# Bessel families from Euclidean orthonormal waves

The fundamental chart transfers an orthonormal family supported inside
it to the configuration torus. A common cutoff then gives a physical
Bessel family.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem memLp_liftedRealCell (b : Box) (G : LiftedConfiguration b → ℝ)
    (hG : MemLp G 2 volume) :
    MemLp (fun X ↦ (G (liftConfiguration b X) : ℂ)) 2 volume :=
  ((hG.ofReal (K := ℂ)).mono_measure Measure.restrict_le_self).comp_measurePreserving
    (measurePreserving_liftConfiguration b)

def liftedRealCellL2 (b : Box) (G : LiftedConfiguration b → ℝ)
    (hG : MemLp G 2 volume) : ConfigurationL2 b :=
  (memLp_liftedRealCell b G hG).toLp (fun X ↦ (G (liftConfiguration b X) : ℂ))

theorem ae_liftedRealCellL2 (b : Box) (G : LiftedConfiguration b → ℝ) (hG : MemLp G 2 volume) :
    liftedRealCellL2 b G hG =ᵐ[volume] fun X ↦ (G (liftConfiguration b X) : ℂ) :=
  (memLp_liftedRealCell b G hG).coeFn_toLp

open Classical in
theorem orthonormal_liftedRealCellL2 {Ω : Type*} (b : Box) (G : Ω → LiftedConfiguration b → ℝ)
    (hG : ∀ a, MemLp (G a) 2 volume)
    (hSup : ∀ a, Function.support (G a) ⊆ fundamentalConfigurationBox b)
    (hOrth : ∀ a d, (∫ X, G a X * G d X) = if a = d then 1 else 0) :
    Orthonormal ℂ (fun a ↦ liftedRealCellL2 b (G a) (hG a)) := by
  classical
  apply orthonormal_iff_ite.2
  intro a d
  have hInner : ⟪liftedRealCellL2 b (G a) (hG a), liftedRealCellL2 b (G d) (hG d)⟫_ℂ =
      ((∫ X, G a (liftConfiguration b X) * G d (liftConfiguration b X) : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ae_liftedRealCellL2 b (G a) (hG a), ae_liftedRealCellL2 b (G d) (hG d)] with X hX hd
    rw [hX, hd, Complex.ofReal_mul]
    simp only [RCLike.inner_apply, Complex.conj_ofReal]
    ring
  change ⟪liftedRealCellL2 b (G a) (hG a), liftedRealCellL2 b (G d) (hG d)⟫_ℂ = _
  have hComp := integral_comp_liftConfiguration_eq b (F := fun X ↦ G a X * G d X)
    (((hG a).aestronglyMeasurable.mul (hG d).aestronglyMeasurable).mono_measure Measure.restrict_le_self)
  have hGlobal : (∫ X in fundamentalConfigurationBox b, G a X * G d X) = ∫ X, G a X * G d X := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro X hX
    have hz := Function.notMem_support.1 (fun h ↦ hX (hSup a h))
    rw [hz, zero_mul]
  rw [hInner, hComp, hGlobal, hOrth a d]
  split_ifs <;> simp

open Classical in
/-- A common Euclidean cutoff applied to orthonormal compact cell waves
gives trial weights for the physical interacting partition function. -/
theorem interactionPartitionFunction_ge_of_realCellCutoff {Ω : Type*} [Fintype Ω]
    (b : Box) (v : Interaction) (T : Temperature) (F G : Ω → LiftedConfiguration b → ℝ)
    (hF : ∀ a, ContDiff ℝ smoothOrder (F a)) (hK : ∀ a, HasCompactSupport (F a))
    (hC : ∀ a, tsupport (F a) ⊆ fundamentalConfigurationInterior b)
    (hSymm : ∀ a (σ : Equiv.Perm (Fin b.particles)) X, F a (X ∘ σ) = F a X)
    (hSep : ∀ a, ∀ X ∈ tsupport (F a), ∀ i j, i ≠ j →
      confinementRange v < torusDistance b.side (projectConfiguration b X i) (projectConfiguration b X j))
    (hG : ∀ a, MemLp (G a) 2 volume)
    (hSup : ∀ a, Function.support (G a) ⊆ fundamentalConfigurationBox b)
    (hOrth : ∀ a d, (∫ X, G a X * G d X) = if a = d then 1 else 0)
    {c : LiftedConfiguration b → ℝ} (hMeas : Measurable c) (hc : ∀ X, c X ∈ Icc 0 1)
    (hEq : ∀ a X, F a X = c X * G a X) :
    (∑ a, trialBoltzmannWeight T (∫ X, F a X ^ 2)
      (∑ p : Direction b, ∫ X, fderiv ℝ (F a) X (Pi.single p.1 (Pi.single p.2 1)) ^ 2)) ≤
      interactionPartitionFunction b v T := by
  classical
  let Z (a : Ω) (X : LiftedConfiguration b) : ℂ := F a X
  have hZ (a : Ω) : ContDiff ℝ smoothOrder (Z a) := Complex.ofRealCLM.contDiff.comp (hF a)
  have hSupport (a : Ω) : tsupport (Z a) ⊆ tsupport (F a) :=
    closure_mono fun X hX ↦ show F a X ≠ 0 from fun hz ↦ hX (by simp only [Z, hz, Complex.ofReal_zero])
  have hZK (a : Ω) : HasCompactSupport (Z a) :=
    (hK a).of_isClosed_subset (isClosed_tsupport _) (hSupport a)
  have hZC (a : Ω) : tsupport (Z a) ⊆ fundamentalConfigurationInterior b := (hSupport a).trans (hC a)
  have hZSymm (a : Ω) (σ : Equiv.Perm (Fin b.particles)) (X : LiftedConfiguration b) :
      Z a (X ∘ σ) = Z a X :=
    congrArg Complex.ofReal (hSymm a σ X)
  have hZSep (a : Ω) (X : LiftedConfiguration b) (hX : X ∈ tsupport (Z a))
      (i j : Fin b.particles) (hij : i ≠ j) :
      confinementRange v < torusDistance b.side (projectConfiguration b X i) (projectConfiguration b X j) :=
    hSep a X (hSupport a hX) i j hij
  let f (a : Ω) := euclideanCellSmoothTest b v (Z a) (hZ a) (hZK a) (hZC a) (hZSep a)
  let raw (a : Ω) := liftedRealCellL2 b (G a) (hG a)
  have hRaw : Orthonormal ℂ raw := orthonormal_liftedRealCellL2 b G hG hSup hOrth
  have hB (x : ConfigurationL2 b) : (∑ a, ‖⟪(f a).jet.1, x⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2 := by
    refine sum_inner_sq_le_of_commonCutoff raw (fun a ↦ (f a).jet.1) hRaw
      (hMeas.comp (measurePreserving_liftConfiguration b).measurable)
      (fun X ↦ (hc (liftConfiguration b X)).1) (fun X ↦ (hc (liftConfiguration b X)).2) ?_ x
    intro a
    filter_upwards [(f a).memLp.coeFn_toLp, ae_liftedRealCellL2 b (G a) (hG a)] with X hX hR
    change (f a).jet.1 X = (c (liftConfiguration b X) : ℂ) * raw a X
    rw [show (f a).jet.1 X = (F a (liftConfiguration b X) : ℂ) from hX,
      show raw a X = (G a (liftConfiguration b X) : ℂ) from hR, hEq, Complex.ofReal_mul]
  have hD (a : Ω) (X e : LiftedConfiguration b) :
      fderiv ℝ (Z a) X e = (fderiv ℝ (F a) X e : ℂ) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp X
      (((hF a).differentiable (by simp)).differentiableAt.hasFDerivAt)
    exact congrArg (fun A : LiftedConfiguration b →L[ℝ] ℂ ↦ A e) h.fderiv
  simpa only [Z, hD, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    interactionPartitionFunction_ge_of_euclideanCellTrials b v T Z hZ hZK hZC hZSymm hZSep hB

end
end BoseEinstein
