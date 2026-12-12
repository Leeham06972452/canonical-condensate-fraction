import BoseEinstein.DeletionTransportSeparatedGibbs

/-!
# Conditional section likelihoods on the separated graph

The resampling step changes only the selected blocks. On the separated graph,
the fixed blocks contribute a common factor to the two section partition
functions. This identifies the likelihood of a conditional block update with
the likelihood of the product Gibbs law, on the support of the original law.
-/

namespace BoseEinstein

open Filter MeasureTheory

noncomputable section

variable {J : Type*} [DecidableEq J] {Ω : J → Type*}

/-- Replace the coordinates in the selected blocks by new coordinates. -/
def deletionSectionUpdate (S : Finset J) (u : (j : J) → Ω j)
    (v : (j : S) → Ω j) (j : J) : Ω j :=
  if hj : j ∈ S then v ⟨j, hj⟩ else u j

@[simp] theorem deletionSectionUpdate_selected (S : Finset J) (u : (j : J) → Ω j)
    (v : (j : S) → Ω j) (j : S) : deletionSectionUpdate S u v j = v j := by
  simp [deletionSectionUpdate, j.property]

@[simp] theorem deletionSectionUpdate_exterior (S : Finset J) (u : (j : J) → Ω j)
    (v : (j : S) → Ω j) {j : J} (hj : j ∉ S) : deletionSectionUpdate S u v j = u j := by
  simp [deletionSectionUpdate, hj]

variable [∀ j, MeasurableSpace (Ω j)]

/-- Integrate a weight over the selected coordinates at fixed exterior
positions. -/
def deletionSectionPartition (μ : (j : J) → Measure (Ω j)) (S : Finset J)
    (F : ((j : J) → Ω j) → ℝ) (u : (j : J) → Ω j) : ℝ :=
  ∫ v, F (deletionSectionUpdate S u v) ∂(Measure.pi fun j : S ↦ μ j)

variable [Fintype J]

/-- The section partition function of a product weight is the product of
the fixed exterior weights and the selected partition functions. -/
theorem deletionSectionPartition_prod (μ : (j : J) → Measure (Ω j))
    [∀ j, SigmaFinite (μ j)] (S : Finset J) (f : (j : J) → Ω j → ℝ) (u : (j : J) → Ω j) :
    deletionSectionPartition μ S (fun x ↦ ∏ j, f j (x j)) u =
      (∏ j ∈ Finset.univ \ S, f j (u j)) * ∏ j ∈ S, ∫ x, f j x ∂μ j := by
  have hPoint (v : (j : S) → Ω j) :
      (∏ j, f j (deletionSectionUpdate S u v j)) =
        (∏ j ∈ Finset.univ \ S, f j (u j)) * ∏ j : S, f j (v j) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      rw [deletionSectionUpdate_exterior S u v (Finset.mem_sdiff.mp hj).2]
    · rw [← Finset.prod_attach S]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [deletionSectionUpdate_selected]
  simp_rw [deletionSectionPartition, hPoint]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun j : S ↦ f j)]
  congr 1
  exact Finset.prod_attach S (fun j ↦ ∫ x, f j x ∂μ j)

/-- The conditional Gibbs likelihood that replaces precisely the selected
coordinates. The ratio of the pointwise weights is taken at the current
configuration. -/
def deletionSectionLikelihood (μ : (j : J) → Measure (Ω j)) (S : Finset J)
    (F G : ((j : J) → Ω j) → ℝ) (u : (j : J) → Ω j) : ℝ :=
  (deletionSectionPartition μ S F u / deletionSectionPartition μ S G u) * (G u / F u)

theorem deletionSectionLikelihood_prod_of_outside_eq
    (μ : (j : J) → Measure (Ω j)) [∀ j, SigmaFinite (μ j)] (S : Finset J)
    (f g : (j : J) → Ω j → ℝ) (hOutside : ∀ j ∉ S, g j = f j)
    (hPart : ∀ j ∉ S, (∫ x, f j x ∂μ j) ≠ 0) (u : (j : J) → Ω j)
    (hSupport : (∏ j, f j (u j)) ≠ 0) :
    deletionSectionLikelihood μ S (fun x ↦ ∏ j, f j (x j)) (fun x ↦ ∏ j, g j (x j)) u =
      deletionConditionalLikelihood (Measure.pi μ)
        (fun x ↦ ∏ j, f j (x j)) (fun x ↦ ∏ j, g j (x j)) u := by
  classical
  let F j := ∫ x, f j x ∂μ j
  let G j := ∫ x, g j x ∂μ j
  have hW : (∏ j ∈ Finset.univ \ S, f j (u j)) ≠ 0 := by
    intro h
    rw [← Finset.prod_sdiff (Finset.subset_univ S), h, zero_mul] at hSupport
    exact hSupport rfl
  have hZ : (∏ j ∈ Finset.univ \ S, F j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hPart j (Finset.mem_sdiff.mp hj).2
  have hOutsideW : (∏ j ∈ Finset.univ \ S, g j (u j)) = ∏ j ∈ Finset.univ \ S, f j (u j) :=
    Finset.prod_congr rfl fun j hj ↦ congrFun (hOutside j (Finset.mem_sdiff.mp hj).2) _
  have hOutsideZ : (∏ j ∈ Finset.univ \ S, G j) = ∏ j ∈ Finset.univ \ S, F j := by
    apply Finset.prod_congr rfl
    intro j hj
    dsimp only [F, G]
    rw [hOutside j (Finset.mem_sdiff.mp hj).2]
  simp only [deletionSectionLikelihood, deletionSectionPartition_prod,
    deletionConditionalLikelihood, integral_fintype_prod_eq_prod f, integral_fintype_prod_eq_prod g]
  change (((∏ j ∈ Finset.univ \ S, f j (u j)) * ∏ j ∈ S, F j) /
      ((∏ j ∈ Finset.univ \ S, g j (u j)) * ∏ j ∈ S, G j)) * _ =
    ((∏ j, F j) / (∏ j, G j)) * _
  rw [hOutsideW, mul_div_mul_left _ _ hW,
    ← Finset.prod_sdiff (f := F) (Finset.subset_univ S),
    ← Finset.prod_sdiff (f := G) (Finset.subset_univ S),
    hOutsideZ, mul_div_mul_left _ _ hZ]

end
end BoseEinstein
