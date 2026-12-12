import BoseEinstein.FreeResolvent
import BoseEinstein.OperatorDomain

/-!
# Free Hamiltonian and its shifted inverse

The domain comprises square-summable occupation coefficients after weighting
by the kinetic energy. The previously constructed free resolvent is the
two-sided inverse of this operator plus a real positive shift.
-/

namespace BoseEinstein

open scoped InnerProductSpace

noncomputable section

private def kineticCoefficients (b : Box) :
    BosonicL2 b →ₗ[ℂ] (Occupation b.particles → ℂ) where
  toFun ψ n := (occupationKineticEnergy b.side n : ℂ) * (occupationBasis b).repr ψ n
  map_add' ψ φ := by
    funext n
    simp only [map_add, lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    funext n
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The maximal domain of the free kinetic-energy multiplier. -/
def freeHamiltonianDomain (b : Box) : Submodule ℂ (BosonicL2 b) where
  carrier := { ψ | Memℓp (kineticCoefficients b ψ) 2 }
  zero_mem' := by
    change Memℓp (kineticCoefficients b 0) 2
    rw [map_zero]
    exact zero_memℓp
  add_mem' := by
    intro x y hx hy
    change Memℓp (kineticCoefficients b (x + y)) 2
    rw [map_add]
    exact Memℓp.add hx hy
  smul_mem' := by
    intro c x hx
    change Memℓp (kineticCoefficients b (c • x)) 2
    rw [map_smul]
    exact Memℓp.const_smul hx c

private def kineticToLp (b : Box) :
    freeHamiltonianDomain b →ₗ[ℂ] lp (fun _ : Occupation b.particles ↦ ℂ) 2 where
  toFun ψ := ⟨kineticCoefficients b ψ.val, ψ.property⟩
  map_add' ψ φ := by
    apply lp.ext
    change kineticCoefficients b (ψ.val + φ.val) =
      kineticCoefficients b ψ.val + kineticCoefficients b φ.val
    exact map_add (kineticCoefficients b) _ _
  map_smul' c ψ := by
    apply lp.ext
    change kineticCoefficients b (c • ψ.val) = c • kineticCoefficients b ψ.val
    exact map_smul (kineticCoefficients b) _ _

/-- The free Hamiltonian realized as the diagonal kinetic-energy multiplier. -/
def freeHamiltonian (b : Box) : BosonicL2 b →ₗ.[ℂ] BosonicL2 b where
  domain := freeHamiltonianDomain b
  toFun := (occupationBasis b).repr.symm.toLinearEquiv.toLinearMap.comp (kineticToLp b)

theorem repr_freeHamiltonian_apply (b : Box) (ψ : (freeHamiltonian b).domain)
    (n : Occupation b.particles) :
    (occupationBasis b).repr (freeHamiltonian b ψ) n =
      (occupationKineticEnergy b.side n : ℂ) * (occupationBasis b).repr ψ.val n := by
  change (occupationBasis b).repr ((occupationBasis b).repr.symm (kineticToLp b ψ)) n = _
  rw [(occupationBasis b).repr.apply_symm_apply]
  rfl

theorem freeResolvent_mem_freeHamiltonianDomain (b : Box) (s : ℝ) (hs : 0 < s) (x : BosonicL2 b) :
    freeResolvent b s hs x ∈ (freeHamiltonian b).domain := by
  change Memℓp (kineticCoefficients b (freeResolvent b s hs x)) 2
  have heq : kineticCoefficients b (freeResolvent b s hs x) =
      (occupationBasis b).repr (x - (s : ℂ) • freeResolvent b s hs x) := by
    funext n
    have h := repr_freeResolvent_shift_mul b s hs x n
    rw [Complex.ofReal_add, add_mul] at h
    change (occupationKineticEnergy b.side n : ℂ) * (occupationBasis b).repr (freeResolvent b s hs x) n = _
    simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    exact eq_sub_of_add_eq h
  rw [heq]
  exact lp.memℓp _

theorem repr_shiftedFreeHamiltonian_apply (b : Box) (s : ℝ) (ψ : (freeHamiltonian b).domain)
    (n : Occupation b.particles) :
    (occupationBasis b).repr (freeHamiltonian b ψ + (s : ℂ) • ψ.val) n =
      (occupationKineticEnergy b.side n + s : ℝ) * (occupationBasis b).repr ψ.val n := by
  simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, repr_freeHamiltonian_apply, Complex.ofReal_add, add_mul]

theorem shiftedFreeHamiltonian_freeResolvent (b : Box) (s : ℝ) (hs : 0 < s) (x : BosonicL2 b) :
    freeHamiltonian b ⟨freeResolvent b s hs x, freeResolvent_mem_freeHamiltonianDomain b s hs x⟩ +
      (s : ℂ) • freeResolvent b s hs x = x := by
  apply (occupationBasis b).repr.injective
  apply lp.ext
  funext n
  rw [repr_shiftedFreeHamiltonian_apply]
  exact repr_freeResolvent_shift_mul b s hs x n

theorem freeResolvent_shiftedFreeHamiltonian (b : Box) (s : ℝ) (hs : 0 < s)
    (ψ : (freeHamiltonian b).domain) :
    freeResolvent b s hs (freeHamiltonian b ψ + (s : ℂ) • ψ.val) = ψ.val := by
  apply (occupationBasis b).repr.injective
  apply lp.ext
  funext n
  have hn : ((occupationKineticEnergy b.side n + s : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos_of_nonneg_of_pos (occupationKineticEnergy_nonneg b.side n) hs).ne'
  apply mul_left_cancel₀ hn
  rw [repr_freeResolvent_shift_mul, repr_shiftedFreeHamiltonian_apply]

theorem occupationBasis_mem_freeHamiltonianDomain (b : Box) (n : Occupation b.particles) :
    (occupationBasis b) n ∈ (freeHamiltonian b).domain := by
  classical
  change Memℓp (kineticCoefficients b ((occupationBasis b) n)) 2
  have h : kineticCoefficients b ((occupationBasis b) n) =
      ⇑(lp.single (E := fun _ : Occupation b.particles ↦ ℂ) 2 n
        (occupationKineticEnergy b.side n : ℂ)) := by
    funext m
    change (occupationKineticEnergy b.side m : ℂ) * (occupationBasis b).repr ((occupationBasis b) n) m = _
    rw [(occupationBasis b).repr_self]
    by_cases hmn : m = n
    · subst m
      simp only [lp.single_apply_self, mul_one]
    · simp only [lp.single_apply_ne _ _ _ hmn, mul_zero]
  rw [h]
  exact lp.memℓp _

theorem dense_freeHamiltonianDomain (b : Box) : Dense ((freeHamiltonian b).domain : Set (BosonicL2 b)) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.2
  apply top_unique
  rw [← (occupationBasis b).dense_span]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.2
  rintro _ ⟨n, rfl⟩
  exact occupationBasis_mem_freeHamiltonianDomain b n

theorem freeHamiltonian_isFormalAdjoint (b : Box) :
    (freeHamiltonian b).IsFormalAdjoint (freeHamiltonian b) := by
  intro ψ φ
  let R := freeResolvent b 1 zero_lt_one
  have hψ : R (freeHamiltonian b ψ + ψ.val) = ψ.val := by
    simpa only [Complex.ofReal_one, one_smul] using freeResolvent_shiftedFreeHamiltonian b 1 zero_lt_one ψ
  have hφ : R (freeHamiltonian b φ + φ.val) = φ.val := by
    simpa only [Complex.ofReal_one, one_smul] using freeResolvent_shiftedFreeHamiltonian b 1 zero_lt_one φ
  have h := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_freeResolvent b 1 zero_lt_one))
    (freeHamiltonian b ψ + ψ.val) (freeHamiltonian b φ + φ.val)
  change ⟪R (freeHamiltonian b ψ + ψ.val), freeHamiltonian b φ + φ.val⟫_ℂ =
    ⟪freeHamiltonian b ψ + ψ.val, R (freeHamiltonian b φ + φ.val)⟫_ℂ at h
  rw [hψ, hφ, inner_add_right, inner_add_left] at h
  exact (add_right_cancel h).symm

theorem isSelfAdjoint_freeHamiltonian (b : Box) : IsSelfAdjoint (freeHamiltonian b) :=
  isSelfAdjoint_of_shift_surjective (dense_freeHamiltonianDomain b) (freeHamiltonian_isFormalAdjoint b) 1
    fun x ↦ ⟨⟨freeResolvent b 1 zero_lt_one x, freeResolvent_mem_freeHamiltonianDomain b 1 zero_lt_one x⟩,
      shiftedFreeHamiltonian_freeResolvent b 1 zero_lt_one x⟩

end
end BoseEinstein
