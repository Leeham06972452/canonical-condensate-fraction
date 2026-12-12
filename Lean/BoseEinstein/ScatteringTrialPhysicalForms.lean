import BoseEinstein.ScatteringTrialPhysicalMultiplier
import BoseEinstein.OccupationBasis

/-!
# Physical form vectors for filtered occupation waves

The torus profile multiplies a finite plane-wave sum. Its hard-core
margin puts the resulting wave in the closure of admissible smooth tests.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private def occupationRepresentative (b : Box) (a : Occupation b.particles) (X : Configuration b) : ℂ :=
  occupationNormalization a * ∑ k : AssignmentFiber a, configurationWave b k.val X

private theorem occupationRepresentative_contDiff (b : Box) (a : Occupation b.particles) :
    ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦
      occupationRepresentative b a (projectConfiguration b X)) := by
  apply contDiff_const.mul
  exact ContDiff.sum fun k _ ↦ contDiff_configurationWave_lift b (Subtype.val k)

set_option maxHeartbeats 750000 in
private theorem occupationWave_ae_representative (b : Box) (a : Occupation b.particles) :
    occupationWave b a =ᵐ[volume] occupationRepresentative b a := by
  classical
  let w (k : AssignmentFiber a) := configurationFourierBasis b k.val
  let W (k : AssignmentFiber a) (X : Configuration b) := configurationWave b k.val X
  have hAE : ∀ᵐ X ∂(volume : Measure (Configuration b)), ∀ k, w k X = W k X :=
    ae_all_iff.mpr (fun k ↦ configurationFourierBasis_ae_eq b k.val)
  have hSum : (∑ k, w k : ConfigurationL2 b) =ᵐ[volume] fun X ↦ ∑ k, W k X := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ w, hAE] with X hX hWX
    rw [hX]
    exact Finset.sum_congr rfl (fun k _ ↦ hWX k)
  unfold occupationWave occupationRepresentative
  filter_upwards [Lp.coeFn_smul (occupationNormalization a) (∑ k, w k), hSum]
    with X hMul hSumX
  rw [hMul, Pi.smul_apply, smul_eq_mul, hSumX]

variable {L : SideLength}

private def filteredOccupationTest (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (n : ℕ) (a : Occupation n) : SmoothTest ⟨n, L⟩ v := by
  let b : Box := ⟨n, L⟩
  let g (X : Configuration b) := (f.factor n X : ℂ) * occupationRepresentative b a X
  refine SmoothTest.ofContDiff b v g ((f.factor_contDiff n).mul (occupationRepresentative_contDiff b a)) ?_
  refine (closure_mono ?_).trans (f.factor_support_allowed n v hf)
  intro X hX h0
  apply hX
  change (f.factor n X : ℂ) * occupationRepresentative b a X = 0
  rw [show (f.factor n X : ℂ) = 0 from h0, zero_mul]

private theorem filteredOccupationTest_wave (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (n : ℕ) (a : Occupation n) :
    (filteredOccupationTest f v hf n a).jet.1 = (f.multiplier n (occupationBasis ⟨n, L⟩ a)).val := by
  let b : Box := ⟨n, L⟩
  let g := filteredOccupationTest f v hf n a
  have hF := f.multiplier_ae n (occupationBasis b a)
  rw [occupationBasis_apply] at hF
  apply Lp.ext
  filter_upwards [g.memLp.coeFn_toLp, hF, occupationWave_ae_representative b a] with X hG hMul hRep
  change g.jet.1 X = g.toFun X at hG
  change (f.multiplier n (occupationVector b a)).val X =
    (f.factor n X : ℂ) * occupationWave b a X at hMul
  change g.jet.1 X = (f.multiplier n (occupationBasis b a)).val X
  rw [hG, occupationBasis_apply, hMul, hRep]
  rfl

/-- The physical form vector obtained by multiplying one occupation
basis vector by the Jastrow product. -/
def ScatteringTrialProfile.occupationForm (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (n : ℕ) (a : Occupation n) : hilbertFormDomain ⟨n, L⟩ v := by
  let b : Box := ⟨n, L⟩
  let g := filteredOccupationTest f v hf n a
  refine ⟨(hilbertJetEquiv b).symm g.jet, (mem_hilbertFormDomain b v _).2 ?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨subset_closure ⟨g, rfl⟩, ?_⟩
  rw [show g.jet.1 = _ from filteredOccupationTest_wave f v hf n a]
  exact (mem_bosonicSubmodule b _).1 (f.multiplier n (occupationBasis b a)).property

theorem ScatteringTrialProfile.occupationForm_embedding (f : ScatteringTrialProfile L) (v : Interaction)
    (hf : f.admissible v) (n : ℕ) (a : Occupation n) :
    formEmbedding ⟨n, L⟩ v (f.occupationForm v hf n a) = f.multiplier n (occupationBasis ⟨n, L⟩ a) := by
  apply Subtype.ext
  rw [formEmbedding_val]
  change ((hilbertJetEquiv ⟨n, L⟩) ((hilbertJetEquiv ⟨n, L⟩).symm
    (filteredOccupationTest f v hf n a).jet)).1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply, filteredOccupationTest_wave]

end
end BoseEinstein
