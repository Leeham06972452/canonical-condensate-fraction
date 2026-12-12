import BoseEinstein.Diagonal
import BoseEinstein.IdealGas

/-!
# Free resolvent in the bosonic occupation basis

Each diagonal entry is the reciprocal of the free occupation energy plus a
positive shift. Summability of the ideal Boltzmann weights implies that the
entries vanish along the cofinite filter.
-/

namespace BoseEinstein

open Filter
open scoped ComplexConjugate InnerProductSpace Topology

noncomputable section

theorem occupationKineticEnergy_nonneg {N : ℕ} (L : SideLength) (n : Occupation N) :
    0 ≤ occupationKineticEnergy L n :=
  Multiset.sum_nonneg fun _ hx ↦ by
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.1 hx
    exact sq_nonneg _

theorem eventually_lt_occupationKineticEnergy (b : Box) (M : ℝ) :
    ∀ᶠ n : Occupation b.particles in cofinite, M < occupationKineticEnergy b.side n := by
  let T : Temperature := ⟨1, zero_lt_one⟩
  have hz := (summable_idealBoltzmannWeights b T).tendsto_cofinite_zero
  have he := (tendsto_order.1 hz).2 _ (Real.exp_pos (-M))
  refine he.mono fun n hn ↦ ?_
  have hlt := Real.exp_lt_exp.1 hn
  simp only [T, div_one] at hlt
  linarith

private def freeResolventEntry (b : Box) (s : ℝ) (n : Occupation b.particles) : ℂ :=
  ((occupationKineticEnergy b.side n + s)⁻¹ : ℝ)

private theorem norm_freeResolventEntry (b : Box) {s : ℝ} (hs : 0 < s) (n : Occupation b.particles) :
    ‖freeResolventEntry b s n‖ = (occupationKineticEnergy b.side n + s)⁻¹ := by
  have hpos := add_pos_of_nonneg_of_pos (occupationKineticEnergy_nonneg b.side n) hs
  simp only [freeResolventEntry, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hpos.le)]

private theorem norm_freeResolventEntry_le (b : Box) {s : ℝ} (hs : 0 < s) (n : Occupation b.particles) :
    ‖freeResolventEntry b s n‖ ≤ s⁻¹ := by
  rw [norm_freeResolventEntry b hs]
  simpa only [one_div] using (one_div_le_one_div_of_le hs
    (le_add_of_nonneg_left (occupationKineticEnergy_nonneg b.side n)))

private theorem tendsto_freeResolventEntry (b : Box) {s : ℝ} (hs : 0 < s) :
    Tendsto (freeResolventEntry b s) cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  refine (eventually_lt_occupationKineticEnergy b ε⁻¹).mono (fun n hn ↦ ?_)
  rw [dist_zero_right, norm_freeResolventEntry b hs, ← one_div,
    div_lt_iff₀ (add_pos_of_nonneg_of_pos (occupationKineticEnergy_nonneg b.side n) hs)]
  have he : 1 / ε < occupationKineticEnergy b.side n + s := (by rwa [one_div] : 1 / ε <
    occupationKineticEnergy b.side n).trans_le (le_add_of_nonneg_right hs.le)
  simpa only [mul_comm ε] using (div_lt_iff₀ hε).1 he

private def freeResolventDiagonal (b : Box) (s : ℝ) (hs : 0 < s) :
    lp (fun _ : Occupation b.particles ↦ ℂ) 2 →L[ℂ] lp (fun _ : Occupation b.particles ↦ ℂ) 2 :=
  diagonalLp (freeResolventEntry b s) (inv_nonneg.mpr hs.le) (norm_freeResolventEntry_le b hs)

/-- The positive-shift free resolvent acting on the physical bosonic space. -/
def freeResolvent (b : Box) (s : ℝ) (hs : 0 < s) : BosonicL2 b →L[ℂ] BosonicL2 b :=
  let U := (occupationBasis b).repr.toContinuousLinearEquiv
  U.symm.toContinuousLinearMap.comp ((freeResolventDiagonal b s hs).comp U.toContinuousLinearMap)

private theorem repr_freeResolvent (b : Box) (s : ℝ) (hs : 0 < s) (ψ : BosonicL2 b) :
    (occupationBasis b).repr (freeResolvent b s hs ψ) =
      freeResolventDiagonal b s hs ((occupationBasis b).repr ψ) := by
  unfold freeResolvent
  exact (occupationBasis b).repr.apply_symm_apply _

theorem repr_freeResolvent_apply (b : Box) (s : ℝ) (hs : 0 < s) (ψ : BosonicL2 b)
    (n : Occupation b.particles) :
    (occupationBasis b).repr (freeResolvent b s hs ψ) n =
      ((occupationKineticEnergy b.side n + s)⁻¹ : ℝ) * (occupationBasis b).repr ψ n := by
  rw [repr_freeResolvent]
  rfl

theorem repr_freeResolvent_shift_mul (b : Box) (s : ℝ) (hs : 0 < s) (ψ : BosonicL2 b)
    (n : Occupation b.particles) :
    (occupationKineticEnergy b.side n + s : ℝ) * (occupationBasis b).repr (freeResolvent b s hs ψ) n =
      (occupationBasis b).repr ψ n := by
  rw [repr_freeResolvent_apply, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (occupationKineticEnergy_nonneg b.side n) hs).ne',
    Complex.ofReal_one, one_mul]

theorem norm_freeResolvent_le (b : Box) (s : ℝ) (hs : 0 < s) :
    ‖freeResolvent b s hs‖ ≤ s⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs.le)
  intro x
  have hD : ‖freeResolventDiagonal b s hs‖ ≤ s⁻¹ := norm_diagonalLp_le _ _ _
  calc
    ‖freeResolvent b s hs x‖ = ‖(occupationBasis b).repr (freeResolvent b s hs x)‖ := by simp
    _ = ‖freeResolventDiagonal b s hs ((occupationBasis b).repr x)‖ := by rw [repr_freeResolvent]
    _ ≤ s⁻¹ * ‖(occupationBasis b).repr x‖ := (freeResolventDiagonal b s hs).le_of_opNorm_le hD _
    _ = s⁻¹ * ‖x‖ := by simp

theorem freeResolvent_injective (b : Box) (s : ℝ) (hs : 0 < s) :
    Function.Injective (freeResolvent b s hs) := by
  have hd : Function.Injective (freeResolventDiagonal b s hs) := by
    apply diagonalLp_injective
    intro n
    unfold freeResolventEntry
    exact_mod_cast (inv_ne_zero (add_pos_of_nonneg_of_pos (occupationKineticEnergy_nonneg b.side n) hs).ne')
  exact (occupationBasis b).repr.symm.injective.comp (hd.comp (occupationBasis b).repr.injective)

theorem isSelfAdjoint_freeResolvent (b : Box) (s : ℝ) (hs : 0 < s) :
    IsSelfAdjoint (freeResolvent b s hs) := by
  have hd : IsSelfAdjoint (freeResolventDiagonal b s hs) :=
    isSelfAdjoint_diagonalLp _ _ _ (fun n ↦ Complex.conj_ofReal _)
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hd
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  have h := hsym ((occupationBasis b).repr ψ) ((occupationBasis b).repr φ)
  change ⟪freeResolventDiagonal b s hs ((occupationBasis b).repr ψ), (occupationBasis b).repr φ⟫_ℂ =
    ⟪(occupationBasis b).repr ψ, freeResolventDiagonal b s hs ((occupationBasis b).repr φ)⟫_ℂ at h
  rw [← repr_freeResolvent, ← repr_freeResolvent, (occupationBasis b).repr.inner_map_map,
    (occupationBasis b).repr.inner_map_map] at h
  exact h

theorem isCompactOperator_freeResolvent (b : Box) (s : ℝ) (hs : 0 < s) :
    IsCompactOperator (freeResolvent b s hs) := by
  have hd : IsCompactOperator (freeResolventDiagonal b s hs) :=
    isCompactOperator_diagonalLp _ _ _ (tendsto_freeResolventEntry b hs)
  let U := (occupationBasis b).repr.toContinuousLinearEquiv
  exact (hd.comp_clm U.toContinuousLinearMap).clm_comp U.symm.toContinuousLinearMap

end
end BoseEinstein
