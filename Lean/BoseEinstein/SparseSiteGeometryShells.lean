import BoseEinstein.SparseSiteGeometry

/-!
# Integrating over sparse probes on mesoscopic shells

The shell bounds allow overlapping probes. A probe can meet a given
shell only when its center lies within the corresponding enlarged box.
The integral uses the mass of that box's probes and a shellwise upper
bound for the density.
-/

namespace BoseEinstein.SparseSiteGeometry

open Finset MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

theorem mem_box_iff_dist_le {x p : Point} {a : ℝ} (ha : 0 ≤ a) :
    x ∈ box p a ↔ dist x p ≤ a := by
  simp only [box, mem_ofPred_eq, dist_pi_le_iff ha, Real.dist_eq]

/-- Shells based on the coordinate-box distance. -/
def shell (p : Point) (a : ℝ) (j : ℕ) : Set Point :=
  {x | (j : ℝ) * a ≤ dist x p ∧ dist x p < (j + 1 : ℕ) * a}

theorem measurableSet_shell (p : Point) (a : ℝ) (j : ℕ) : MeasurableSet (shell p a j) :=
  (measurableSet_le measurable_const (measurable_id.dist measurable_const)).inter
    (measurableSet_lt (measurable_id.dist measurable_const) measurable_const)

theorem exists_mem_shell (p x : Point) {a : ℝ} (ha : 0 < a) :
    ∃ j : ℕ, x ∈ shell p a j := by
  let t := dist x p / a
  have h₁ := Nat.floor_le (div_nonneg (dist_nonneg (x := x) (y := p)) ha.le)
  have h₂ := Nat.lt_floor_add_one t
  refine ⟨⌊t⌋₊, (le_div_iff₀ ha).mp h₁, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using (div_lt_iff₀ ha).mp h₂

variable {ι : Type*}

private theorem shell_inter_subset {S : Finset ι} (z : ι → Point) (Q : ι → Set Point)
    (p : Point) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ 2 * a)
    (hQ : ∀ i ∈ S, Q i ⊆ box (z i) b) (j : ℕ) :
    (⋃ i ∈ S, Q i) ∩ shell p a j ⊆
      ⋃ i ∈ S.filter (fun i ↦ z i ∈ box p ((j + 3 : ℕ) * a)), Q i := by
  rintro x ⟨hx, hShell⟩
  obtain ⟨i, hi, hxQ⟩ := mem_iUnion₂.mp hx
  have hclose : dist (z i) x ≤ b := by
    rw [dist_comm]
    exact (mem_box_iff_dist_le hb).mp (hQ i hi hxQ)
  have hdist : dist (z i) p ≤ (j + 3 : ℕ) * a := by
    have hUpper := (dist_triangle (z i) x p).trans (add_le_add hclose hShell.2.le)
    push_cast at hUpper ⊢
    linarith
  have hz := (mem_box_iff_dist_le (by positivity)).mpr hdist
  exact mem_iUnion₂.mpr ⟨i, mem_filter.mpr ⟨hi, hz⟩, hxQ⟩

/-- The probe mass in a shell is at most the mass of one probe times
the sparse count at scale `a` times the cubic shell covering factor. -/
theorem measure_probe_shell_le {μ : Measure Point} {S : Finset ι} {z : ι → Point}
    {r K C ν a b : ℝ} {V : ℝ≥0∞} (hr : 0 < r) (hGrowth : Growth S z r K C ν)
    (hra : r ≤ a) (haK : a ≤ 4 * K) (hb : 0 ≤ b) (hba : b ≤ 2 * a)
    (Q : ι → Set Point) (hQ : ∀ i ∈ S, Q i ⊆ box (z i) b)
    (hV : ∀ i ∈ S, μ (Q i) ≤ V) (p : Point) (j : ℕ) :
    μ ((⋃ i ∈ S, Q i) ∩ shell p a j) ≤
      ENNReal.ofReal (((2 * (j + 3) + 1 : ℕ) : ℝ) ^ 3 * (C * (a / r) ^ ν)) * V := by
  let T := S.filter (fun i ↦ z i ∈ box p ((j + 3 : ℕ) * a))
  have hCard := card_filter_box_le_of_growth hr hGrowth p (j + 3) hra haK le_rfl
  calc
    _ ≤ μ (⋃ i ∈ T, Q i) := measure_mono (shell_inter_subset z Q p (hr.trans_le hra) hb hba hQ j)
    _ ≤ ∑ i ∈ T, μ (Q i) := measure_biUnion_finset_le T Q
    _ ≤ ∑ _i ∈ T, V := Finset.sum_le_sum (fun i hi ↦ hV i (mem_filter.mp hi).1)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
      simpa [T] using ENNReal.ofReal_le_ofReal hCard

/-- Shellwise estimates for a nonnegative kernel can be integrated over the
union of all sparse probes, even when the probes overlap. -/
theorem lintegral_sparse_probes_le_shell_sum {μ : Measure Point} {S : Finset ι}
    {z : ι → Point} {r K C ν a b : ℝ} {V : ℝ≥0∞} (hr : 0 < r)
    (hGrowth : Growth S z r K C ν) (hra : r ≤ a) (haK : a ≤ 4 * K)
    (hb : 0 ≤ b) (hba : b ≤ 2 * a) (Q : ι → Set Point)
    (hQ : ∀ i ∈ S, Q i ⊆ box (z i) b) (hV : ∀ i ∈ S, μ (Q i) ≤ V)
    (hMeas : ∀ i ∈ S, MeasurableSet (Q i))
    (p : Point) (f : Point → ℝ≥0∞) (w : ℕ → ℝ≥0∞)
    (hf : ∀ j x, x ∈ shell p a j → f x ≤ w j) :
    (∫⁻ x in ⋃ i ∈ S, Q i, f x ∂μ) ≤
      ∑' j : ℕ, w j *
        (ENNReal.ofReal (((2 * (j + 3) + 1 : ℕ) : ℝ) ^ 3 * (C * (a / r) ^ ν)) * V) := by
  let D := ⋃ i ∈ S, Q i
  let E : ℕ → Set Point := fun j ↦ D ∩ shell p a j
  have hD : MeasurableSet D := S.measurableSet_biUnion hMeas
  have hE (j : ℕ) : MeasurableSet (E j) := hD.inter (measurableSet_shell p a j)
  have hSubset : D ⊆ ⋃ j, E j := by
    intro x hx
    obtain ⟨j, hj⟩ := exists_mem_shell p x (hr.trans_le hra)
    exact mem_iUnion.mpr ⟨j, hx, hj⟩
  have hShell (j : ℕ) :
      (∫⁻ x in E j, f x ∂μ) ≤ w j *
        (ENNReal.ofReal (((2 * (j + 3) + 1 : ℕ) : ℝ) ^ 3 * (C * (a / r) ^ ν)) * V) := by
    calc
      _ ≤ ∫⁻ _x in E j, w j ∂μ :=
        lintegral_mono_ae (ae_restrict_mem (hE j) |>.mono (fun x hx ↦ hf j x hx.2))
      _ = w j * μ (E j) := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := by
        gcongr
        exact measure_probe_shell_le hr hGrowth hra haK hb hba Q hQ hV p j
  change (∫⁻ x in D, f x ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ x in ⋃ j, E j, f x ∂μ := lintegral_mono_set hSubset
    _ ≤ ∑' j, ∫⁻ x in E j, f x ∂μ := lintegral_iUnion_le _ _
    _ ≤ _ := ENNReal.tsum_le_tsum hShell

end
end BoseEinstein.SparseSiteGeometry
