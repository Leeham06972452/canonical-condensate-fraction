import BoseEinstein.TraceFromEigen

/-!
# Trace invariance for a supported operator

When a self-adjoint labelled operator maps the bosonic sector into a
closed supported sector, its squared trace over occupations equals the
trace over an orthonormal basis of the supported sector.
-/

namespace BoseEinstein

open scoped ENNReal InnerProductSpace
noncomputable section

set_option maxHeartbeats 850000 in
/-- The squared output norms sum to the same trace in both sectors. -/
theorem occupationTrace_eq_isometricSubspaceTrace {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : Box) (B : HilbertBasis ι ℂ H) (J : H →ₗᵢ[ℂ] BosonicL2 b)
    (A : ConfigurationL2 b →L[ℂ] ConfigurationL2 b) (hA : IsSelfAdjoint A)
    (S : H →L[ℂ] H)
    (hRange : ∀ y : BosonicL2 b, ∃ x, (J x).val = A y.val)
    (hJ : ∀ x, A (J x).val = (J (S x)).val) :
    (∑' n : Occupation b.particles, ENNReal.ofReal (‖A ((occupationBasis b) n).val‖ ^ 2)) =
      ∑' i, ENNReal.ofReal (‖S (B i)‖ ^ 2) := by
  let O := occupationBasis b
  let U (i : ι) (n : Occupation b.particles) :=
    ENNReal.ofReal (‖⟪(J (B i)).val, A (O n).val⟫_ℂ‖ ^ 2)
  have hRow (n : Occupation b.particles) : (∑' i, U i n) = ENNReal.ofReal (‖A (O n).val‖ ^ 2) := by
    obtain ⟨x, hx⟩ := hRange (O n)
    have hNorm : ‖A (O n).val‖ = ‖x‖ := by rw [← hx]; exact J.norm_map _
    have hInner (i : ι) : U i n = ENNReal.ofReal (‖⟪B i, x⟫_ℂ‖ ^ 2) := by
      unfold U
      rw [← hx]
      change ENNReal.ofReal (‖⟪J (B i), J x⟫_ℂ‖ ^ 2) = _
      rw [J.inner_map_map]
    simp_rw [hInner, tsum_ofReal_norm_sq_inner_basis, hNorm]
  have hCol (i : ι) : (∑' n, U i n) = ENNReal.ofReal (‖S (B i)‖ ^ 2) := by
    have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
    have hInner (n : Occupation b.particles) :
        U i n = ENNReal.ofReal (‖⟪O n, J (S (B i))⟫_ℂ‖ ^ 2) := by
      unfold U
      have he : ⟪A (J (B i)).val, (O n).val⟫_ℂ = ⟪(J (B i)).val, A (O n).val⟫_ℂ := hs _ _
      rw [← he, hJ, norm_inner_symm]
      rfl
    simp_rw [hInner, tsum_ofReal_norm_sq_inner_basis, J.norm_map]
  calc
    _ = ∑' n, ∑' i, U i n := tsum_congr (fun n ↦ (hRow n).symm)
    _ = ∑' i, ∑' n, U i n := ENNReal.tsum_comm
    _ = _ := tsum_congr hCol

end
end BoseEinstein
