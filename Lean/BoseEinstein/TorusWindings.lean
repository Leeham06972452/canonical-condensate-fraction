import BoseEinstein.Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Unfolding a torus coordinate into its windings

Lebesgue measure on the real line splits into translates of a single
torus cell. Applying this to a nonnegative measurable integrand gives
the periodized endpoint density without dropping any windings.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal Function

noncomputable section

private def windingInterval (L : SideLength) (n : ℤ) : Set ℝ :=
  Ico ((n : ℝ) * L.val) ((n : ℝ) * L.val + L.val)

private theorem iUnion_windingInterval (L : SideLength) :
    (⋃ n : ℤ, windingInterval L n) = univ := by
  ext x
  refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ?_⟩
  let n := ⌊x / L.val⌋
  refine mem_iUnion.mpr ⟨n, ?_⟩
  change (n : ℝ) * L.val ≤ x ∧ x < (n : ℝ) * L.val + L.val
  exact ⟨sub_nonneg.mp (Int.sub_floor_div_mul_nonneg x L.property),
    (sub_lt_iff_lt_add.mp (Int.sub_floor_div_mul_lt x L.property)).trans_eq (add_comm _ _)⟩

private theorem pairwise_disjoint_windingInterval (L : SideLength) :
    Pairwise (Disjoint on windingInterval L) := by
  have hordered (m n : ℤ) (h : m < n) : Disjoint (windingInterval L m) (windingInterval L n) := by
    have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
    have hmul := mul_le_mul_of_nonneg_right hmn L.property.le
    rw [add_mul, one_mul] at hmul
    exact disjoint_left.2 (fun _ hx hy ↦ (hx.2.trans_le hmul).not_ge hy.1)
  intro m n hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hordered m n h
  · exact (hordered n m h).symm

private theorem liftedCoordinate_of_mem_Ico (L : SideLength) {x : ℝ} (hx : x ∈ Ico 0 L.val) :
    liftedCoordinate L (x : AddCircle L.val) = x := by
  have hx' : x ∈ Ico 0 (0 + L.val) := by simpa only [zero_add] using hx
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq hx')

/-- Integrating over all real displacements is summing the torus integral
over every integer winding. -/
theorem lintegral_eq_tsum_winding (L : SideLength) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x) = ∑' n : ℤ, ∫⁻ y : AddCircle L.val, F (liftedCoordinate L y + (n : ℝ) * L.val) := by
  have hmeas (n : ℤ) : MeasurableSet (windingInterval L n) := measurableSet_Ico
  calc
    _ = ∫⁻ x in ⋃ n : ℤ, windingInterval L n, F x := by rw [iUnion_windingInterval, Measure.restrict_univ]
    _ = ∑' n : ℤ, ∫⁻ x in windingInterval L n, F x :=
      lintegral_iUnion hmeas (pairwise_disjoint_windingInterval L) F
    _ = _ := by
      apply tsum_congr
      intro n
      let a := (n : ℝ) * L.val
      let T (x : ℝ) := x + a
      have hT : Measurable T := measurable_id.add measurable_const
      have hmap : (volume : Measure ℝ).map T = volume := map_add_right_eq_self _ _
      have hpre : T ⁻¹' windingInterval L n = Ico 0 L.val := by
        ext x
        change a ≤ x + a ∧ x + a < a + L.val ↔ 0 ≤ x ∧ x < L.val
        constructor
        · rintro ⟨h₁, h₂⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h₁, h₂⟩
          exact ⟨by linarith, by linarith⟩
      let G (y : AddCircle L.val) := F (liftedCoordinate L y + a)
      calc
        _ = ∫⁻ x in windingInterval L n, F x ∂(volume : Measure ℝ).map T := by rw [hmap]
        _ = ∫⁻ x in Ico 0 L.val, F (x + a) := by
          rw [setLIntegral_map (hmeas n) hF hT, hpre]
        _ = ∫⁻ x in Ico 0 L.val, G (x : AddCircle L.val) := by
          apply setLIntegral_congr_fun measurableSet_Ico
          intro x hx
          dsimp only [G]
          rw [liftedCoordinate_of_mem_Ico L hx]
        _ = ∫⁻ x in Ioc 0 (0 + L.val), G (x : AddCircle L.val) := by
          rw [zero_add, restrict_Ico_eq_restrict_Ioc]
        _ = _ := AddCircle.lintegral_preimage L.val 0 G

/-- The pushforward of a Lebesgue density to one torus coordinate. -/
theorem map_torusCoordinate_withDensity (L : SideLength) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ((volume : Measure ℝ).withDensity F).map (fun x : ℝ ↦ (x : AddCircle L.val)) =
      (volume : Measure (AddCircle L.val)).withDensity
        (fun y ↦ ∑' n : ℤ, F (liftedCoordinate L y + (n : ℝ) * L.val)) := by
  let π (x : ℝ) := (x : AddCircle L.val)
  have hπ : Measurable π := AddCircle.measurable_mk'
  have hperiod (x : ℝ) (n : ℤ) : π (x + (n : ℝ) * L.val) = π x := by
    change ((x + (n : ℝ) * L.val : ℝ) : AddCircle L.val) = (x : AddCircle L.val)
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]
  have hlift (y : AddCircle L.val) : π (liftedCoordinate L y) = y := by
    change ((AddCircle.equivIco L.val 0 y).val : AddCircle L.val) = y
    exact (AddCircle.equivIco L.val 0).symm_apply_apply y
  ext S hS
  rw [Measure.map_apply hπ hS, withDensity_apply F (hπ hS), withDensity_apply _ hS,
    ← lintegral_indicator (hπ hS), ← lintegral_indicator hS]
  rw [lintegral_eq_tsum_winding L (hF.indicator (hπ hS))]
  let G (n : ℤ) (y : AddCircle L.val) := F (liftedCoordinate L y + (n : ℝ) * L.val)
  have hSpecial (n : ℤ) : Measurable (S.indicator (G n)) :=
    (hF.comp ((measurable_liftedCoordinate L).add measurable_const)).indicator hS
  calc
    _ = ∑' n : ℤ, ∫⁻ y, S.indicator (G n) y := by
      apply tsum_congr
      intro n
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ S
      · have hy' : liftedCoordinate L y + (n : ℝ) * L.val ∈ π ⁻¹' S := by
          change π _ ∈ S
          rwa [hperiod, hlift]
        simp only [G, indicator_of_mem hy', indicator_of_mem hy]
      · have hy' : liftedCoordinate L y + (n : ℝ) * L.val ∉ π ⁻¹' S := by
          change π _ ∉ S
          rwa [hperiod, hlift]
        simp only [indicator_of_notMem hy', indicator_of_notMem hy]
    _ = ∫⁻ y, ∑' n : ℤ, S.indicator (G n) y := (lintegral_tsum (fun n ↦ (hSpecial n).aemeasurable)).symm
    _ = _ := by
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ S <;> simp [hy, G]



/-- Unfold all coordinates of a finite product torus at once. -/
theorem lintegral_eq_tsum_winding_pi (L : SideLength) {ι : Type*} [Fintype ι]
    {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z) = ∑' n : ι → ℤ, ∫⁻ y : ι → AddCircle L.val,
      F (fun i ↦ liftedCoordinate L (y i) + (n i : ℝ) * L.val) := by
  let D (n : ι → ℤ) : Set (ι → ℝ) := univ.pi (fun i ↦ windingInterval L (n i))
  let U : Set (ι → ℝ) := univ.pi (fun _ ↦ Ico 0 L.val)
  let π (z : ι → ℝ) : ι → AddCircle L.val := fun i ↦ (z i : AddCircle L.val)
  have hU : MeasurableSet U := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)
  have hD (n : ι → ℤ) : MeasurableSet (D n) := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)
  have hDU : (⋃ n, D n) = univ := by
    ext z
    refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ?_⟩
    have hz (i : ι) : z i ∈ ⋃ n : ℤ, windingInterval L n := by rw [iUnion_windingInterval]; exact mem_univ _
    choose n hn using (fun i ↦ mem_iUnion.mp (hz i))
    exact mem_iUnion.mpr ⟨n, mem_univ_pi.mpr hn⟩
  have hdisj : Pairwise (Disjoint on D) := by
    intro n m hnm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hnm
    exact disjoint_left.2 (fun z hn hm ↦
      (disjoint_left.mp (pairwise_disjoint_windingInterval L hi))
        (mem_univ_pi.mp hn i) (mem_univ_pi.mp hm i))
  have hπ : MeasurePreserving π ((volume : Measure (ι → ℝ)).restrict U)
      (volume : Measure (ι → AddCircle L.val)) := by
    refine ⟨measurable_pi_iff.mpr (fun _ ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply _)), ?_⟩
    have hμ : (volume : Measure (ι → ℝ)).restrict U =
        Measure.pi (fun _ : ι ↦ (volume : Measure ℝ).restrict (Ico 0 L.val)) := by
      dsimp only [U]
      rw [volume_pi, Measure.restrict_pi_pi]
    let _ : ∀ (_ : ι), SigmaFinite ((volume : Measure ℝ).restrict (Ico 0 L.val)) := fun _ ↦ inferInstance
    rw [hμ, volume_pi, Measure.pi_map_pi (f := fun _ (z : ℝ) ↦ (z : AddCircle L.val))
      (fun _ ↦ AddCircle.measurable_mk'.aemeasurable)]
    congr 1
    funext i
    simpa only [zero_add, restrict_Ico_eq_restrict_Ioc] using (AddCircle.measurePreserving_mk L.val 0).map_eq
  let _ : (volume : Measure (ι → ℝ)).IsAddLeftInvariant := by
    rw [volume_pi]
    exact Measure.pi.isAddLeftInvariant _
  let _ : (volume : Measure (ι → ℝ)).IsAddRightInvariant := IsAddLeftInvariant.isAddRightInvariant
  calc
    _ = ∫⁻ z in ⋃ n, D n, F z := by rw [hDU, Measure.restrict_univ]
    _ = ∑' n : ι → ℤ, ∫⁻ z in D n, F z := lintegral_iUnion hD hdisj F
    _ = _ := by
      apply tsum_congr
      intro n
      let a : ι → ℝ := fun i ↦ (n i : ℝ) * L.val
      let T (z : ι → ℝ) := z + a
      have hT : Measurable T := measurable_id.add measurable_const
      have hmap : (volume : Measure (ι → ℝ)).map T = volume := map_add_right_eq_self _ _
      have hpre : T ⁻¹' D n = U := by
        ext z
        change z + a ∈ D n ↔ z ∈ U
        simp only [D, U, mem_univ_pi, Pi.add_apply]
        apply forall_congr'
        intro i
        change a i ≤ z i + a i ∧ z i + a i < a i + L.val ↔ 0 ≤ z i ∧ z i < L.val
        constructor
        · rintro ⟨h₁, h₂⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h₁, h₂⟩
          exact ⟨by linarith, by linarith⟩
      let G (y : ι → AddCircle L.val) := F (fun i ↦ liftedCoordinate L (y i) + a i)
      have hG : Measurable G := hF.comp (measurable_pi_iff.mpr (fun i ↦
        ((measurable_liftedCoordinate L).comp (measurable_pi_apply i)).add measurable_const))
      calc
        _ = ∫⁻ z in D n, F z ∂(volume : Measure (ι → ℝ)).map T := by rw [hmap]
        _ = ∫⁻ z in U, F (z + a) := by rw [setLIntegral_map (hD n) hF hT, hpre]
        _ = ∫⁻ z in U, G (π z) := by
          apply setLIntegral_congr_fun hU
          intro z hz
          change F (z + a) = F (fun i ↦ liftedCoordinate L (z i : AddCircle L.val) + a i)
          congr 1
          funext i
          rw [Pi.add_apply, liftedCoordinate_of_mem_Ico L (mem_univ_pi.mp hz i)]
        _ = _ := hπ.lintegral_comp hG

end
end BoseEinstein
