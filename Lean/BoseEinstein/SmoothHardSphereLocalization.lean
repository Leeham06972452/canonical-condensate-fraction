import BoseEinstein.SmoothFormCutoff
import BoseEinstein.VacancyFormLocalization

/-!
# Localization by an actual smooth cutoff

Multiplication acts on the closed hard-sphere form domain. Applying it
twice provides the squared-cutoff test needed in the weak eigenform
equation.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The localized form vector, with its weak derivatives. -/
def multiplyHilbertForm (b : Box) (v : Interaction)
    (c : Configuration b → ℝ) (hc : MemLp (fun X ↦ (c X : ℂ)) ∞ volume)
    (d : Direction b → Configuration b → ℝ) (hd : ∀ p, MemLp (fun X ↦ (d p X : ℂ)) ∞ volume)
    (hSmooth : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ (c (projectConfiguration b X) : ℂ)))
    (hDer : ∀ p X, coordinateDerivative b (fun Y ↦ (c Y : ℂ)) p X = (d p X : ℂ))
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b), c (relabelConfiguration b σ X) = c X)
    (u : hilbertFormDomain b v) : hilbertFormDomain b v := by
  let J := hilbertJetEquiv b
  let U := multiplyFormJet b c hc d hd (J u.val)
  have hU : U ∈ formDomain b v := multiplyFormJet_mem_formDomain b v c hc d hd hSmooth hDer hSym
    ((mem_hilbertFormDomain b v u.val).mp u.property)
  refine ⟨J.symm U, (mem_hilbertFormDomain b v _).mpr ?_⟩
  change J (J.symm U) ∈ formDomain b v
  rwa [J.apply_symm_apply]

theorem hilbertJetEquiv_multiplyHilbertForm (b : Box) (v : Interaction)
    (c : Configuration b → ℝ) (hc : MemLp (fun X ↦ (c X : ℂ)) ∞ volume)
    (d : Direction b → Configuration b → ℝ) (hd : ∀ p, MemLp (fun X ↦ (d p X : ℂ)) ∞ volume)
    (hSmooth : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ (c (projectConfiguration b X) : ℂ)))
    (hDer : ∀ p X, coordinateDerivative b (fun Y ↦ (c Y : ℂ)) p X = (d p X : ℂ))
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b), c (relabelConfiguration b σ X) = c X)
    (u : hilbertFormDomain b v) :
    hilbertJetEquiv b (multiplyHilbertForm b v c hc d hd hSmooth hDer hSym u).val =
      multiplyFormJet b c hc d hd (hilbertJetEquiv b u.val) :=
  (hilbertJetEquiv b).apply_symm_apply _

set_option maxHeartbeats 850000 in
/-- The energy formula for a hard-sphere eigenvector localized by a
real permutation-invariant smooth cutoff. -/
theorem hardSphereEigenform_smoothCutoff_energy_eq (b : Box) (a : {a : ℝ // 0 < a}) (i : HardSphereEigenIndex b a)
    (c : Configuration b → ℝ) (hc : MemLp (fun X ↦ (c X : ℂ)) ∞ volume)
    (d : Direction b → Configuration b → ℝ) (hd : ∀ p, MemLp (fun X ↦ (d p X : ℂ)) ∞ volume)
    (hSmooth : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ (c (projectConfiguration b X) : ℂ)))
    (hDer : ∀ p X, coordinateDerivative b (fun Y ↦ (c Y : ℂ)) p X = (d p X : ℂ))
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b), c (relabelConfiguration b σ X) = c X) :
    let u := hilbertJetEquiv b (hardSphereEigenform b a i).val
    let U := multiplyFormJet b c hc d hd u
    quadraticEnergy b (.hardSphere a) U =
      hardSphereEigenenergy b a i * ‖U.1‖ ^ 2 + ∑ p : Direction b, ‖boundedRealMultiplication (d p) (hd p) u.1‖ ^ 2 := by
  intro u U
  let M := multiplyHilbertForm b (.hardSphere a) c hc d hd hSmooth hDer hSym
  let F := hardSphereEigenform b a i
  let C := boundedRealMultiplication c hc
  let D (p : Direction b) := boundedRealMultiplication (d p) (hd p)
  have hU : hilbertJetEquiv b (M F).val = U :=
    hilbertJetEquiv_multiplyHilbertForm b (.hardSphere a) c hc d hd hSmooth hDer hSym F
  have hV : hilbertJetEquiv b (M (M F)).val = multiplyFormJet b c hc d hd U := by
    rw [show hilbertJetEquiv b (M (M F)).val =
      multiplyFormJet b c hc d hd (hilbertJetEquiv b (M F).val) from
        hilbertJetEquiv_multiplyHilbertForm b (.hardSphere a) c hc d hd hSmooth hDer hSym (M F), hU]
  have hComm (p : Direction b) (f : ConfigurationL2 b) : D p (C f) = C (D p f) := by
    apply Lp.ext
    filter_upwards [boundedRealMultiplication_comp_apply_ae (d p) c (hd p) hc f,
      boundedRealMultiplication_comp_apply_ae c (d p) hc (hd p) f] with X hL hR
    rw [hL, hR, mul_comm (d p X) (c X)]
  have h := hardSphereEigenform_cutoffEnergy_eq b a i C (isSelfAdjoint_boundedRealMultiplication c hc)
    D (M F) (M (M F))
  dsimp only at h
  rw [hU, hV] at h
  apply h rfl (fun _ ↦ rfl) rfl
  intro p
  change C (C (u.2 p) + D p u.1) + D p (C u.1) =
    C (C (u.2 p)) + (2 : ℂ) • C (D p u.1)
  rw [map_add, hComm, two_smul, add_assoc]

end
end BoseEinstein
