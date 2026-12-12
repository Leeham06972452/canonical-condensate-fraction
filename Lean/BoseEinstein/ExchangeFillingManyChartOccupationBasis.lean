import BoseEinstein.ExchangeFillingManyChartProductColumns
import BoseEinstein.ExchangeFillingFockReblockingWave

/-! A common number-graded basis for the simultaneous output. -/
namespace BoseEinstein

open MeasureTheory Set
open scoped Classical InnerProductSpace
noncomputable section

variable {A : Type*} {H : A → Type*} {J : A → Type*}
variable [∀ a, NormedAddCommGroup (H a)] [∀ a, InnerProductSpace ℂ (H a)]

private theorem orthonormal_hilbertFamilySingle [DecidableEq A] (B : ∀ a, HilbertBasis (J a) ℂ (H a)) :
    Orthonormal ℂ (fun p : Σ a, J a ↦ (lp.single 2 p.1 (B p.1 p.2) : lp H 2)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨a, i⟩ ⟨b, j⟩
  rw [lp.inner_single_left]
  by_cases h : a = b
  · subst b
    rw [lp.single_apply_self, orthonormal_iff_ite.mp (B a).orthonormal]
    simp
  · rw [lp.single_apply_ne _ _ _ h, inner_zero_right, ite_eq_right (fun e ↦ h (congrArg Sigma.fst e))]

variable {S : Type*} [Fintype S] {X : S → Type*} [∀ s, MeasurableSpace (X s)]
variable (μ : ∀ s, Measure (X s)) [∀ s, IsFiniteMeasure (μ s)]

/-- Full product position spaces graded by the exact occupation number of each arm.
The bosonic wave uses a subspace of each summand. -/
abbrev ExchangeFillingOccupationAmbient : Type _ := lp (fun k : S → ℕ ↦ ExchangeSectorL2 μ k) 2

/-- A single combined index records the exact particle number and sector basis
mode of each arm. -/
def exchangeFillingOccupationIndexEquiv (I : S → ℕ → Type*) :
    (∀ s, Σ n, I s n) ≃ (Σ k : S → ℕ, ∀ s, I s (k s)) where
  toFun z := ⟨fun s ↦ (z s).1, fun s ↦ (z s).2⟩
  invFun z s := ⟨z.1 s, z.2 s⟩
  left_inv z := funext fun s ↦ Sigma.eta (z s)
  right_inv := by rintro ⟨k, i⟩; rfl

variable {I : S → ℕ → Type*} [∀ s n, Countable (I s n)]

private def exchangeFillingSectorProductBasis (B : ∀ s n, HilbertBasis (I s n) ℂ
    (Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ s))) (k : S → ℕ) :
    HilbertBasis (∀ s, I s (k s)) ℂ (ExchangeSectorL2 μ k) :=
  exchangeFillingProductBasis (fun s ↦ Measure.pi fun _ : Fin (k s) ↦ μ s) (fun s ↦ B s (k s))

private def exchangeFillingOccupationBasisVector (B : ∀ s n, HilbertBasis (I s n) ℂ
    (Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ s))) (i : ∀ s, Σ n, I s n) : ExchangeFillingOccupationAmbient μ :=
  lp.single 2 (fun s ↦ (i s).1) (exchangeFillingSectorProductBasis μ B (fun s ↦ (i s).1) (fun s ↦ (i s).2))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Complete product basis of the simultaneous position wave, preserving
each arm's number block. -/
def exchangeFillingOccupationBasis (B : ∀ s n, HilbertBasis (I s n) ℂ
    (Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ s))) :
    HilbertBasis (∀ s, Σ n, I s n) ℂ (ExchangeFillingOccupationAmbient μ) := by
  let e := exchangeFillingOccupationIndexEquiv I
  have hOrtho : Orthonormal ℂ (exchangeFillingOccupationBasisVector μ B) :=
    (orthonormal_hilbertFamilySingle (exchangeFillingSectorProductBasis μ B)).comp e e.injective
  refine HilbertBasis.mkOfOrthogonalEqBot hOrtho ((Submodule.eq_bot_iff _).2 fun ψ hψ ↦ ?_)
  apply lp.ext
  funext k
  change ψ k = 0
  apply (exchangeFillingSectorProductBasis μ B k).repr.injective
  apply lp.ext
  funext i
  have h₀ := (Submodule.mem_orthogonal _ _).mp hψ _
    (Submodule.subset_span (Set.mem_range_self (fun s ↦ ⟨k s, i s⟩)))
  change ⟪lp.single 2 k (exchangeFillingSectorProductBasis μ B k i), ψ⟫_ℂ = 0 at h₀
  simpa only [HilbertBasis.repr_apply_apply, lp.inner_single_left, inner_zero_right] using h₀

set_option backward.isDefEq.respectTransparency false in
/-- The joint coefficient is the actual product basis coefficient within the
unique indicated occupation sector. -/
theorem exchangeFillingOccupationBasis_repr (B : ∀ s n, HilbertBasis (I s n) ℂ
    (Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ μ s))) (ψ : ExchangeFillingOccupationAmbient μ)
    (i : ∀ s, Σ n, I s n) :
    (exchangeFillingOccupationBasis μ B).repr ψ i =
      (exchangeFillingProductBasis (fun s ↦ Measure.pi fun _ : Fin ((i s).1) ↦ μ s)
        (fun s ↦ B s (i s).1)).repr (ψ (fun s ↦ (i s).1)) (fun s ↦ (i s).2) := by
  simp only [HilbertBasis.repr_apply_apply, exchangeFillingOccupationBasis,
    HilbertBasis.coe_mkOfOrthogonalEqBot, exchangeFillingOccupationBasisVector, lp.inner_single_left,
    exchangeFillingSectorProductBasis]
  rfl

end
end BoseEinstein
