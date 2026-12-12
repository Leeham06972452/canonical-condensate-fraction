import BoseEinstein.CanonicalTerminalNeumannFockDefect

/-! # The finite-dimensional range of the common Neumann Fock projection -/

namespace BoseEinstein

open Set
open scoped ENNReal InnerProductSpace

noncomputable section

variable (o : Fin 3 → ℝ) {l : ℝ} (P N : ℕ)

/-- The range of the common Neumann number-and-mode projection in the actual
Cartesian Fock space. -/
def cartesianNeumannFockCutoffSpace : Submodule ℂ (CartesianCutFock (localHalfOpenCube o l)) :=
  (cartesianNeumannFockProjection o l P N).toLinearMap.range

instance cartesianNeumannFockCutoffSpace_finiteDimensional :
    FiniteDimensional ℂ (cartesianNeumannFockCutoffSpace o (l := l) P N) := by
  let R := CartesianCutFock (localHalfOpenCube o l)
  let A (n : ℕ) (k : Fin n × Fin 3 → ℕ) : R := lp.single 2 n (cartesianNeumannSectorMode o l n k)
  let U : Finset (Σ n : ℕ, Fin n × Fin 3 → ℕ) :=
    (Finset.Iic P).sigma (fun n ↦ Finset.Iic (fun _ : Fin n × Fin 3 ↦ N))
  let V := Submodule.span ℂ ((fun z : Σ n : ℕ, Fin n × Fin 3 → ℕ ↦ A z.1 z.2) '' (U : Set _))
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (U.finite_toSet.image _)
  have hRange : cartesianNeumannFockCutoffSpace o (l := l) P N ≤ V := by
    rintro _ ⟨x, rfl⟩
    change cartesianNeumannFockProjection o l P N x ∈ V
    simp only [cartesianNeumannFockProjection, sum_apply, InnerProductSpace.rankOne_apply]
    apply Submodule.sum_mem
    intro n hn
    apply Submodule.sum_mem
    intro k hk
    have hA : A n k ∈ V := Submodule.subset_span ⟨⟨n, k⟩, Finset.mem_sigma.mpr ⟨hn, hk⟩, rfl⟩
    exact Submodule.smul_mem V _ hA
  exact FiniteDimensional.of_injective (Submodule.inclusion hRange) (Submodule.inclusion_injective hRange)

/-- The explicit common Neumann cutoff is the orthogonal projection onto its
finite-dimensional range. -/
theorem cartesianNeumannFockCutoffSpace_starProjection (hl : 0 < l) :
    (cartesianNeumannFockCutoffSpace o (l := l) P N).starProjection = cartesianNeumannFockProjection o l P N := by
  let Q := cartesianNeumannFockProjection o l P N
  let V := cartesianNeumannFockCutoffSpace o (l := l) P N
  apply ContinuousLinearMap.ext
  intro x
  change V.starProjection x = Q x
  apply V.eq_starProjection_of_mem_orthogonal (show Q x ∈ V from ⟨x, rfl⟩)
  apply (Submodule.mem_orthogonal V _).2
  rintro _ ⟨y, rfl⟩
  change ⟪Q y, x - Q x⟫_ℂ = 0
  have hAdj : Q.adjoint = Q := cartesianNeumannFockProjection_adjoint o P N
  have hQ : Q (x - Q x) = 0 := by
    rw [map_sub, cartesianNeumannFockProjection_idempotent o hl P N, sub_self]
  calc
    _ = ⟪Q.adjoint y, x - Q x⟫_ℂ := by rw [hAdj]
    _ = ⟪y, Q (x - Q x)⟫_ℂ := Q.adjoint_inner_left _ _
    _ = 0 := by rw [hQ, inner_zero_right]

end
end BoseEinstein
