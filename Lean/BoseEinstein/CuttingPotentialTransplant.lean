import BoseEinstein.CuttingCellInteraction

/-!
# Periodized potentials in a transplanted cell

Once the receiving torus is larger than the cell and the interaction
range together, only the zero image contributes within that cell.
The same points on the original torus have at least this repulsion.
-/

namespace BoseEinstein

open scoped ENNReal

noncomputable section

private def cuttingPotentialImage (L : SideLength) (z : Fin 3 → ℝ) (n : Mode) : Position :=
  WithLp.toLp 2 (fun j ↦ z j + L.val * (n j : ℝ))

theorem periodize_coe_eq_tsum_cuttingImages (w : BoundedRepulsion)
    (L : SideLength) (z : Fin 3 → ℝ) :
    w.periodize L (fun j ↦ (z j : AddCircle L.val)) = ∑' n, w.value (cuttingPotentialImage L z n) := by
  let x : Torus L := fun j ↦ (z j : AddCircle L.val)
  have hZ (j : Fin 3) : ∃ c : ℤ, z j - liftedCoordinate L (x j) = (c : ℝ) * L.val := by
    have h₁ : ((liftedCoordinate L (x j) : ℝ) : AddCircle L.val) = x j := AddCircle.coe_equivIco
    have h₀ : ((z j - liftedCoordinate L (x j) : ℝ) : AddCircle L.val) = 0 := by
      rw [AddCircle.coe_sub, h₁]
      change x j - x j = 0
      exact sub_self _
    rw [AddCircle.coe_eq_zero_iff] at h₀
    obtain ⟨c, hc⟩ := h₀
    exact ⟨c, by simpa only [zsmul_eq_mul] using hc.symm⟩
  choose c hc using hZ
  let e : Mode ≃ Mode := Equiv.addRight (-c)
  change (∑' n : Mode, _) = _
  calc
    _ = ∑' n : Mode, w.value (cuttingPotentialImage L z (e n)) := by
      apply tsum_congr
      intro n
      congr 1
      ext j
      change liftedCoordinate L (x j) + L.val * (n j : ℝ) =
        z j + L.val * (((n j - c j : ℤ) : ℝ))
      push_cast
      linear_combination -(hc j)
    _ = _ := e.tsum_eq (fun n : Mode ↦ w.value (cuttingPotentialImage L z n))

private theorem summable_cuttingImages (w : BoundedRepulsion) (L : SideLength) (z : Fin 3 → ℝ) :
    Summable (fun n ↦ w.value (cuttingPotentialImage L z n)) := by
  let K := (⌈(w.range + ‖z‖) / L.val⌉ : ℤ)
  let S := Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-K) K)
  apply summable_of_ne_finset_zero (s := S)
  intro n hn
  by_contra! h
  have hNorm : ‖cuttingPotentialImage L z n‖ ≤ w.range := le_of_not_gt (fun hN ↦ h (w.zero_outside _ hN))
  apply hn
  apply Fintype.mem_piFinset.mpr
  intro j
  have hIm : |z j + L.val * (n j : ℝ)| ≤ w.range := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (cuttingPotentialImage L z n) j).trans hNorm
  have hz : |z j| ≤ ‖z‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm z j
  have hMul : L.val * |(n j : ℝ)| ≤ w.range + ‖z‖ := by
    have he : L.val * (n j : ℝ) = (z j + L.val * (n j : ℝ)) - z j := by ring
    calc
      _ = |L.val * (n j : ℝ)| := by rw [abs_mul, abs_of_pos L.property]
      _ = |(z j + L.val * (n j : ℝ)) - z j| := congrArg abs he
      _ ≤ |z j + L.val * (n j : ℝ)| + |z j| := abs_sub _ _
      _ ≤ _ := add_le_add hIm hz
  have hp : |(n j : ℝ)| ≤ (K : ℝ) :=
    ((le_div_iff₀ L.property).mpr (by rwa [mul_comm])).trans (Int.le_ceil _)
  obtain ⟨h₀, h₁⟩ := abs_le.mp hp
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩

/-- The zero image contributes the full unperiodized potential. -/
theorem boundedRepulsion_le_periodize_coe (w : BoundedRepulsion) (L : SideLength) (z : Fin 3 → ℝ) :
    w.value (WithLp.toLp 2 z) ≤ w.periodize L (fun j ↦ (z j : AddCircle L.val)) := by
  rw [periodize_coe_eq_tsum_cuttingImages]
  have h := (summable_cuttingImages w L z).le_tsum 0 (fun n _ ↦ w.nonnegative (cuttingPotentialImage L z n))
  have hZ : cuttingPotentialImage L z 0 = WithLp.toLp 2 z := by
    ext j
    change z j + L.val * ((0 : ℤ) : ℝ) = z j
    simp
  rwa [hZ] at h

theorem boundedRepulsion_periodize_coe_eq_of_fits (w : BoundedRepulsion) (L : SideLength)
    (z : Fin 3 → ℝ) {s : ℝ} (hz : ∀ j, |z j| ≤ s) (hL : s + w.range < L.val) :
    w.periodize L (fun j ↦ (z j : AddCircle L.val)) = w.value (WithLp.toLp 2 z) := by
  rw [periodize_coe_eq_tsum_cuttingImages]
  have h (n : Mode) (hn : n ≠ 0) : w.value (cuttingPotentialImage L z n) = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
      by_contra! hall
      exact hn (funext hall)
    have hInt : (1 : ℝ) ≤ |(n j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have hL' : L.val ≤ |L.val * (n j : ℝ)| := by
      rw [abs_mul, abs_of_pos L.property]
      exact le_mul_of_one_le_right L.property.le hInt
    have hTri : |L.val * (n j : ℝ)| ≤ |z j + L.val * (n j : ℝ)| + |z j| := by
      have he : L.val * (n j : ℝ) = (z j + L.val * (n j : ℝ)) - z j := by ring
      exact (congrArg abs he).le.trans (abs_sub _ _)
    apply w.zero_outside
    calc
      _ < |z j + L.val * (n j : ℝ)| := by linarith [hz j]
      _ ≤ _ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (cuttingPotentialImage L z n) j
  rw [tsum_eq_single 0 h]
  congr 1
  ext j
  change z j + L.val * ((0 : ℤ) : ℝ) = z j
  simp

/-- Transplanting a localized wave into a sufficiently large torus
cannot increase its intra-cell repulsion. -/
theorem cuttingCellPotential_le_of_transplant (w : BoundedRepulsion) (L L' : SideLength)
    {ι : Type*} [Fintype ι] (X : ι → Fin 3 → ℝ) (a : Fin 3 → ℝ)
    {s : ℝ} (hX : ∀ i j k, |X i k - X j k| ≤ s) (hL : s + w.range < L.val) :
    cuttingCellPotential L w (fun i ↦ X i + a) ≤ cuttingCellPotential L' w X := by
  classical
  unfold cuttingCellPotential
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i ≠ j
  · simp only [ite_eq_left hij]
    let z (k : Fin 3) := X i k - X j k
    have hL₀ : ((fun k ↦ ((X i + a) k : AddCircle L.val)) - fun k ↦ ((X j + a) k : AddCircle L.val)) =
        fun k ↦ (z k : AddCircle L.val) := by
      funext k
      rw [Pi.sub_apply, ← AddCircle.coe_sub]
      congr 1
      change X i k + a k - (X j k + a k) = X i k - X j k
      ring
    have hL₁ : ((fun k ↦ (X i k : AddCircle L'.val)) - fun k ↦ (X j k : AddCircle L'.val)) =
        fun k ↦ (z k : AddCircle L'.val) := funext (fun k ↦ (AddCircle.coe_sub L'.val (X i k) (X j k)).symm)
    rw [hL₀, hL₁, boundedRepulsion_periodize_coe_eq_of_fits w L z (hX i j) hL]
    exact boundedRepulsion_le_periodize_coe w L' z
  · simp [hij]

end
end BoseEinstein
