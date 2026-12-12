import BoseEinstein.ExchangeFillingManyChartFreeEnergy
import BoseEinstein.ExchangeFillingManyChartRankOne
import BoseEinstein.Fourier

/-! Countable configuration bases completing the actual reduced spectral vectors. -/
namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section

/-- Every complete orthonormal basis is countable when the same Hilbert space
already has one countable Hilbert basis. -/
theorem countable_hilbertBasis_of_countable {H I J : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Countable I]
    (A : HilbertBasis I ℂ H) (B : HilbertBasis J ℂ H) : Countable J := by
  have hCover : (⋃ i, Function.support (fun j ↦ ‖B.repr (A i) j‖ ^ 2)) = (Set.univ : Set J) := by
    apply Set.eq_univ_of_forall
    intro j
    apply Set.mem_iUnion.mpr
    by_contra! h
    have hZero : A.repr (B j) = 0 := by
      apply lp.ext
      funext i
      have h0 : ‖B.repr (A i) j‖ ^ 2 = 0 := Function.notMem_support.mp (h i)
      have heN : ‖B.repr (A i) j‖ = 0 := by nlinarith only [h0]
      have he : B.repr (A i) j = 0 := norm_eq_zero.mp heN
      rw [HilbertBasis.repr_apply_apply] at he
      rw [lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
        ← inner_conj_symm (A i) (B j), he, map_zero]
    have h0 : B j = 0 := A.repr.injective (hZero.trans A.repr.map_zero.symm)
    have hN := B.orthonormal.norm_eq_one j
    rw [h0, norm_zero] at hN
    exact zero_ne_one hN
  rw [← Set.countable_univ_iff, ← hCover]
  refine Set.countable_iUnion fun i ↦ ?_
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr (A i))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h.summable.countable_support

set_option maxHeartbeats 1000000 in
/-- At each number, extend the actual physical reduced spectral waves to
a complete countable configuration basis. Empty number blocks can use the
ordinary Fourier basis. -/
theorem FockSpectralTrial.exists_configurationSpectralBasis {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (n : ℕ) :
    ∃ (W : Set (ConfigurationL2 ⟨n, L⟩)) (B : HilbertBasis W ℂ (ConfigurationL2 ⟨n, L⟩)),
      Countable W ∧ ∀ h : 0 < s.numberWeight n,
        ∃ inc : (s.sector n h).Index ↪ W, ∀ a,
          B (inc a) = (formEmbedding ⟨n, L⟩ v ((s.sector n h).state a)).val := by
  classical
  by_cases h : 0 < s.numberWeight n
  · let e := (bosonicSubmodule ⟨n, L⟩).subtypeₗᵢ
    let f := formEmbedding ⟨n, L⟩ v ∘ (s.sector n h).state
    have ho : Orthonormal ℂ (e ∘ f) := (e.orthonormal_comp_iff).2 (s.sector n h).orthonormal_state
    obtain ⟨W, B, hW, hB⟩ := ho.toSubtypeRange.exists_hilbertBasis_extension
    let inc : (s.sector n h).Index ↪ W :=
      ⟨fun a ↦ ⟨e (f a), hW ⟨a, rfl⟩⟩,
        fun a b he ↦ by
          have hVal : (e ∘ f) a = (e ∘ f) b := congrArg (fun z : W ↦ (z : ConfigurationL2 ⟨n, L⟩)) he
          exact ho.linearIndependent.injective hVal⟩
    exact ⟨W, B, countable_hilbertBasis_of_countable (configurationFourierBasis ⟨n, L⟩) B,
      fun _ ↦ ⟨inc, fun a ↦ congrFun hB (inc a)⟩⟩
  · let A := configurationFourierBasis ⟨n, L⟩
    obtain ⟨W, B, _, _⟩ := A.orthonormal.toSubtypeRange.exists_hilbertBasis_extension
    exact ⟨W, B, countable_hilbertBasis_of_countable A B, fun hn ↦ (h hn).elim⟩

end
end BoseEinstein
