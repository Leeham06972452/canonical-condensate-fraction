import BoseEinstein.Model

/-!
# Periodized bounded repulsions

Finite range restricts the periodization sum to a finite cube of lattice
indices independent of the torus position. This supplies boundedness and
measurability of the interaction energy used in the finite-volume form.
-/

namespace BoseEinstein

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

private def imagePosition (L : SideLength) (x : Torus L) (m : Mode) : Position :=
  WithLp.toLp 2 (fun j ↦ liftedCoordinate L (x j) + L.val * (m j : ℝ))

private def periodizationIndices (v : BoundedRepulsion) (L : SideLength) : Finset Mode :=
  Fintype.piFinset fun _ : Fin 3 ↦
    Finset.Icc (-(⌈(v.range + L.val) / L.val⌉ : ℤ)) ⌈(v.range + L.val) / L.val⌉

private theorem mem_periodizationIndices_of_ne_zero (v : BoundedRepulsion) (L : SideLength)
    (x : Torus L) (m : Mode) (hm : v.value (imagePosition L x m) ≠ 0) :
    m ∈ periodizationIndices v L := by
  have hn : ‖imagePosition L x m‖ ≤ v.range :=
    le_of_not_gt fun h ↦ hm (v.zero_outside _ h)
  apply Fintype.mem_piFinset.2
  intro j
  let z := liftedCoordinate L (x j)
  have hz := liftedCoordinate_mem_Ico L (x j)
  have hz' : |z| ≤ L.val := (abs_of_nonneg hz.1).trans_le hz.2.le
  have hcoord : |z + L.val * (m j : ℝ)| ≤ v.range := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (imagePosition L x m) j).trans hn
  have hmult : |L.val * (m j : ℝ)| ≤ v.range + L.val := by
    calc
      |L.val * (m j : ℝ)| = |(z + L.val * (m j : ℝ)) - z| := by congr 1; ring
      _ ≤ |z + L.val * (m j : ℝ)| + |z| := abs_sub _ _
      _ ≤ v.range + L.val := add_le_add hcoord hz'
  have hquot : |(m j : ℝ)| ≤ (v.range + L.val) / L.val := by
    apply (le_div_iff₀ L.property).2
    simpa only [abs_mul, abs_of_nonneg L.property.le, mul_comm L.val] using hmult
  have hceil : |(m j : ℝ)| ≤ (⌈(v.range + L.val) / L.val⌉ : ℤ) :=
    hquot.trans (Int.le_ceil _)
  obtain ⟨hl, hu⟩ := abs_le.mp hceil
  apply Finset.mem_Icc.2
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

private theorem periodize_eq_sum (v : BoundedRepulsion) (L : SideLength) (x : Torus L) :
    v.periodize L x = ∑ m ∈ periodizationIndices v L, v.value (imagePosition L x m) := by
  change (∑' m, v.value (imagePosition L x m)) = _
  exact tsum_eq_sum fun m hm ↦
    not_ne_iff.1 (fun hv ↦ hm (mem_periodizationIndices_of_ne_zero v L x m hv))

private theorem measurable_imagePosition (L : SideLength) (m : Mode) :
    Measurable (fun x ↦ imagePosition L x m) := by
  exact (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
    (Measurable.of_eval fun j ↦ (measurable_liftedCoordinate L |>.comp (measurable_pi_apply j)).add measurable_const)

theorem BoundedRepulsion.measurable_periodize (v : BoundedRepulsion) (L : SideLength) :
    Measurable (v.periodize L) := by
  have heq : v.periodize L = (fun x ↦ ∑ m ∈ periodizationIndices v L, v.value (imagePosition L x m)) :=
    funext (periodize_eq_sum v L)
  rw [heq]
  exact Finset.measurable_sum _ (fun m _ ↦ v.measurable.comp (measurable_imagePosition L m))

theorem BoundedRepulsion.periodize_bounded (v : BoundedRepulsion) (L : SideLength) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, v.periodize L x ≤ C := by
  obtain ⟨C, hC⟩ := v.bounded
  have hC₀ : 0 ≤ C := (v.nonnegative 0).trans (hC 0)
  refine ⟨(periodizationIndices v L).card * C, by positivity, fun x ↦ ?_⟩
  rw [periodize_eq_sum]
  calc
    _ ≤ ∑ _m ∈ periodizationIndices v L, C := Finset.sum_le_sum (fun m _ ↦ hC (imagePosition L x m))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem Interaction.measurable_pairEnergy (v : Interaction) (b : Box) :
    Measurable (v.pairEnergy b) := by
  cases v with
  | hardSphere _ => exact measurable_const
  | bounded w =>
    unfold pairEnergy
    apply Finset.measurable_sum
    intro i _
    exact Finset.measurable_sum _ (fun j _ ↦ (w.measurable_periodize b.side).comp
      ((measurable_pi_apply i).sub (measurable_pi_apply j)))


theorem Interaction.pairEnergy_bounded (v : Interaction) (b : Box) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, v.pairEnergy b X ≤ C := by
  cases v with
  | hardSphere _ => exact ⟨0, le_rfl, fun _ ↦ le_rfl⟩
  | bounded w =>
    obtain ⟨C, hC₀, hC⟩ := w.periodize_bounded b.side
    refine ⟨(b.particles : ℝ) * ((b.particles : ℝ) * C), by positivity, fun X ↦ ?_⟩
    unfold pairEnergy
    calc
      _ ≤ ∑ _i : Fin b.particles, ∑ _j : Fin b.particles, C := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin b.particles ↦ i < j), C :=
            Finset.sum_le_sum (fun j _ ↦ hC (X i - X j))
          _ ≤ ∑ _j : Fin b.particles, C :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ hC₀)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem memLp_pairEnergy (b : Box) (v : Interaction) :
    MemLp (fun X ↦ ((v.pairEnergy b X : ℝ) : ℂ)) ∞ (volume : Measure (Configuration b)) := by
  obtain ⟨C, _, hC⟩ := v.pairEnergy_bounded b
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp (v.measurable_pairEnergy b)).aestronglyMeasurable C ?_
  exact Filter.Eventually.of_forall (fun X ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (v.pairEnergy_nonneg b X)]
      using hC X)

private def pairEnergyLinf (b : Box) (v : Interaction) : Lp ℂ ∞ (volume : Measure (Configuration b)) :=
  (memLp_pairEnergy b v).toLp _

/-- The bounded interaction term acting by multiplication in position space. -/
def pairInteractionOperator (b : Box) (v : Interaction) :
    ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (pairEnergyLinf b v)

theorem pairInteractionOperator_ae_eq (b : Box) (v : Interaction) (ψ : ConfigurationL2 b) :
    pairInteractionOperator b v ψ =ᵐ[volume] fun X ↦ (v.pairEnergy b X : ℂ) * ψ X := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (pairEnergyLinf b v) ψ
  have hv := (memLp_pairEnergy b v).coeFn_toLp
  refine h.trans ?_
  filter_upwards [hv] with X hX
  change (pairEnergyLinf b v) X = _ at hX
  change (pairEnergyLinf b v) X * ψ X = _
  rw [hX]

theorem isSelfAdjoint_pairInteractionOperator (b : Box) (v : Interaction) :
    IsSelfAdjoint (pairInteractionOperator b v) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  change ⟪pairInteractionOperator b v ψ, φ⟫_ℂ = ⟪ψ, pairInteractionOperator b v φ⟫_ℂ
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pairInteractionOperator_ae_eq b v ψ, pairInteractionOperator_ae_eq b v φ] with X hψ hφ
  simp only [RCLike.inner_apply, hψ, hφ, map_mul, Complex.conj_ofReal]
  ring

theorem pairInteractionOperator_inner_re (b : Box) (v : Interaction) (ψ : ConfigurationL2 b) :
    (⟪ψ, pairInteractionOperator b v ψ⟫_ℂ).re = ∫ X, v.pairEnergy b X * ‖ψ X‖ ^ 2 := by
  rw [MeasureTheory.L2.inner_def]
  change RCLike.re (∫ X, ⟪ψ X, (pairInteractionOperator b v ψ) X⟫_ℂ) = _
  rw [← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) ψ (pairInteractionOperator b v ψ))]
  apply integral_congr_ae
  filter_upwards [pairInteractionOperator_ae_eq b v ψ] with X hX
  rw [hX, RCLike.inner_apply, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul]
  change ((v.pairEnergy b X * Complex.normSq (ψ X) : ℝ) : ℂ).re = _
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Periodization retains the evenness coming from radiality. -/
theorem BoundedRepulsion.periodize_neg (v : BoundedRepulsion) (L : SideLength) (x : Torus L) :
    v.periodize L (-x) = v.periodize L x := by
  classical
  have hcarry (j : Fin 3) : ∃ m : ℤ,
      (m : ℝ) * L.val = liftedCoordinate L (-x j) + liftedCoordinate L (x j) := by
    have hx : ((liftedCoordinate L (x j) : ℝ) : AddCircle L.val) = x j :=
      AddCircle.coe_equivIco
    have hn : ((liftedCoordinate L (-x j) : ℝ) : AddCircle L.val) = -x j :=
      AddCircle.coe_equivIco
    have hzero :
        ((liftedCoordinate L (-x j) + liftedCoordinate L (x j) : ℝ) : AddCircle L.val) = 0 := by
      rw [AddCircle.coe_add, hn, hx, neg_add_cancel]
    rw [AddCircle.coe_eq_zero_iff] at hzero
    simpa only [zsmul_eq_mul] using hzero
  choose c hc using hcarry
  let e : Mode ≃ Mode :=
    { toFun := fun m ↦ -m - c
      invFun := fun m ↦ -m - c
      left_inv := fun m ↦ by funext j; change -(-m j - c j) - c j = m j; omega
      right_inv := fun m ↦ by funext j; change -(-m j - c j) - c j = m j; omega }
  have hImage (m : Mode) : imagePosition L (-x) m = -imagePosition L x (e m) := by
    ext j
    change liftedCoordinate L (-x j) + L.val * (m j : ℝ) =
      -(liftedCoordinate L (x j) + L.val * ((-m j - c j : ℤ) : ℝ))
    push_cast
    linear_combination -(hc j)
  change (∑' m, v.value (imagePosition L (-x) m)) = ∑' m, v.value (imagePosition L x m)
  calc
    _ = ∑' m, v.value (imagePosition L x (e m)) := by
      apply tsum_congr
      intro m
      apply v.radial
      rw [hImage, norm_neg]
    _ = _ := e.tsum_eq (fun m ↦ v.value (imagePosition L x m))

end
end BoseEinstein
