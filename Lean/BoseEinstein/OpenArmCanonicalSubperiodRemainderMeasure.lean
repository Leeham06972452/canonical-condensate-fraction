import BoseEinstein.OpenArmCanonicalSubperiodRemainderLaw

/-! # A single tagged measure for the physical diagonal remainders -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box)

/-- The surviving selections that leave both arms at the root free. -/
def subperiodRootFreeSelections (root : Fin b.particles) (F : Finset (Fin b.particles)) :
    Finset (RemainingArm F → Bool) :=
  Finset.univ.filter fun s ↦ root ∉ subperiodSplitRecordedMarkSet b F s

/-- The full physical record tag on a common remainder fibre. -/
abbrev SubperiodRemainderTag :=
  Σ i : Fin b.particles, Σ F : survivingSubperiodFrozenSets b i,
    Σ s : subperiodRootFreeSelections b i F.val.val,
      (CanonicalRecordedAnchors (subperiodSplitRecordedMarkSet b F.val.val s.val)) ×
        CanonicalRecordedAnchors (subperiodSplitRecordedMarkSet b F.val.val s.val)

namespace SubperiodRemainderTag

variable {b}

def frozen (t : SubperiodRemainderTag b) : Finset (Fin b.particles) := t.2.1.val.val

theorem root_not_mem_frozen (t : SubperiodRemainderTag b) : t.1 ∉ t.frozen :=
  (Finset.mem_filter.mp t.2.1.property).2

def selection (t : SubperiodRemainderTag b) : RemainingArm t.frozen → Bool := t.2.2.1.val

def recorded (t : SubperiodRemainderTag b) : Finset (Fin b.particles) :=
  subperiodSplitRecordedMarkSet b t.frozen t.selection

def leftAssignment (t : SubperiodRemainderTag b) : Equiv.Perm (Fin b.particles) :=
  canonicalRecordedAnchorRepresentative t.recorded t.2.2.2.1

def rightAssignment (t : SubperiodRemainderTag b) : Equiv.Perm (Fin b.particles) :=
  canonicalRecordedAnchorRepresentative t.recorded t.2.2.2.2

end SubperiodRemainderTag

/-- The actual frozen and unfrozen-bath coordinates at one recorded tag. -/
abbrev SubperiodRemainderFibre (t : SubperiodRemainderTag b) :=
  SubperiodFrozenMarkExterior b t.frozen × UnfrozenBathPositions b t.1 t.frozen

/-- The common remainder keeps the root, frozen set, selection, and both
recorded anchor lists. -/
abbrev SubperiodRemainder := Σ t : SubperiodRemainderTag b, SubperiodRemainderFibre b t

private theorem measurable_subperiodRemainder_mk (t : SubperiodRemainderTag b) :
    Measurable (Sigma.mk t : SubperiodRemainderFibre b t → SubperiodRemainder b) :=
  Measurable.of_le_map (iInf_le _ t)

private theorem measurable_subperiodRemainder_of_fibres {Y : Type*} [MeasurableSpace Y]
    {f : SubperiodRemainder b → Y}
    (hf : ∀ t : SubperiodRemainderTag b, Measurable (fun p : SubperiodRemainderFibre b t ↦ f ⟨t, p⟩)) :
    Measurable f := by
  apply Measurable.of_comap_le
  refine le_iInf fun t ↦ ?_
  rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
  exact (hf t).comap_le

variable (l : ℝ) {r : ℝ} (hr : 0 < r)

/-- The frozen canonical prior times free bath volume at a given tag. -/
def subperiodRemainderFibreReference (t : SubperiodRemainderTag b) :
    Measure (SubperiodRemainderFibre b t) :=
  (canonicalSubperiodFrozenMarkPrior b l hr t.leftAssignment t.rightAssignment t.frozen).prod volume

variable (v : Interaction) (T : Temperature)

/-- The single tagged measure with the original canonical normalization. -/
def canonicalSubperiodRemainderReference : Measure (SubperiodRemainder b) :=
  ((ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
      (b.particles.factorial : ℝ≥0∞)⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹) •
    ∑ t : SubperiodRemainderTag b, (subperiodRemainderFibreReference b l hr t).map (Sigma.mk t)

/-- The common physical reference is finite whenever the canonical
partition function admits its usual positive normalization. -/
theorem isFiniteMeasure_canonicalSubperiodRemainderReference (hl : 0 < l)
    (hZ : 0 < interactionPartitionFunction b v T) :
    IsFiniteMeasure (canonicalSubperiodRemainderReference b l hr v T) := by
  have hν : IsFiniteMeasure (subperiodMarkExteriorPrior b l) := subperiodMarkExteriorPrior_isFinite b hl
  have h (t : SubperiodRemainderTag b) : IsFiniteMeasure (subperiodRemainderFibreReference b l hr t) := by
    unfold subperiodRemainderFibreReference canonicalSubperiodFrozenMarkPrior
    infer_instance
  have hZ' : (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hZ)
  have hN : (b.particles.factorial : ℝ≥0∞)⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (by exact_mod_cast Nat.factorial_pos b.particles)
  refine ⟨?_⟩
  rw [canonicalSubperiodRemainderReference, Measure.smul_apply, Measure.finsetSum_apply]
  apply ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hZ' hN) hN)
  refine ENNReal.sum_lt_top.mpr fun t _ ↦ ?_
  have := h t
  rw [Measure.map_apply (measurable_subperiodRemainder_mk b t) MeasurableSet.univ, Set.preimage_univ]
  exact measure_lt_top _ _

variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

/-- One grouped split density on the tagged canonical remainder. -/
def canonicalSubperiodGroupedDensity (q : ℝ) (x y : Torus b.side) (p : SubperiodRemainder b) : ℝ≥0∞ :=
  let t := p.1
  canonicalSubperiodRemainderDensity b t.1 v l hr t.leftAssignment t.rightAssignment t.frozen
    t.root_not_mem_frozen radius regularity clearance anchorCap visitorCap baseline fill t.recorded q
    t.selection x y p.2

local notation "g" => canonicalSubperiodGroupedDensity b l hr v radius regularity clearance anchorCap visitorCap baseline fill

theorem measurable_canonicalSubperiodGroupedDensity (q : ℝ) (x y : Torus b.side) :
    Measurable (g q x y) :=
  measurable_subperiodRemainder_of_fibres b fun t ↦
    measurable_canonicalSubperiodRemainderDensity b t.1 v l hr t.leftAssignment t.rightAssignment t.frozen
      t.root_not_mem_frozen radius regularity clearance anchorCap visitorCap baseline fill t.recorded q
      t.selection x y

/-- Integrating over the tagged common measure sums the original record
integrals with their canonical normalization. -/
private theorem lintegral_canonicalSubperiodRemainderReference (f : SubperiodRemainder b → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ p, f p ∂canonicalSubperiodRemainderReference b l hr v T) =
      ((ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
        (b.particles.factorial : ℝ≥0∞)⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹) *
          ∑ t : SubperiodRemainderTag b, ∫⁻ p, f (Sigma.mk t p) ∂subperiodRemainderFibreReference b l hr t := by
  rw [canonicalSubperiodRemainderReference, lintegral_smul_measure, lintegral_finsetSum_measure]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ lintegral_map hf (measurable_subperiodRemainder_mk b t)

set_option maxHeartbeats 2000000 in
/-- The single tagged affinity is the original canonical sum of the
physical diagonal affinities, with the same normalization. -/
theorem lintegral_canonicalSubperiodGrouped_affinity_eq (hl : 0 < l) (q : ℝ) (x y : Torus b.side) :
    (∫⁻ p, (g q x x p * g q y y p) ^ (1 / 2 : ℝ)
      ∂canonicalSubperiodRemainderReference b l hr v T) =
      canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance anchorCap visitorCap
        baseline fill T q x y := by
  let f (p : SubperiodRemainder b) := (g q x x p * g q y y p) ^ (1 / 2 : ℝ)
  have hf : Measurable f := ((measurable_canonicalSubperiodGroupedDensity b l hr v radius regularity
    clearance anchorCap visitorCap baseline fill q x x).mul
    (measurable_canonicalSubperiodGroupedDensity b l hr v radius regularity clearance
      anchorCap visitorCap baseline fill q y y)).pow_const _
  let mass (t : SubperiodRemainderTag b) :=
    ∫⁻ p, f (Sigma.mk t p) ∂subperiodRemainderFibreReference b l hr t
  change (∫⁻ p, f p ∂canonicalSubperiodRemainderReference b l hr v T) = _
  rw [lintegral_canonicalSubperiodRemainderReference b l hr v T f hf]
  unfold canonicalSubperiodRecordedAffinity
  congr 1
  change (∑ t : SubperiodRemainderTag b, mass t) = _
  rw [show (∑ t : SubperiodRemainderTag b, mass t) =
      ∑ i : Fin b.particles, ∑ F : survivingSubperiodFrozenSets b i,
        ∑ s : subperiodRootFreeSelections b i F.val.val,
          ∑ k : CanonicalRecordedAnchors (subperiodSplitRecordedMarkSet b F.val.val s.val),
            ∑ m : CanonicalRecordedAnchors (subperiodSplitRecordedMarkSet b F.val.val s.val),
              mass ⟨i, F, s, k, m⟩ by
    simp only [SubperiodRemainderTag, Fintype.sum_sigma, Fintype.sum_prod_type]]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro F _
  let S := subperiodRootFreeSelections b i F.val.val
  let hF := (Finset.mem_filter.mp F.property).2
  calc
    _ = ∑ s : S, subperiodSplitRecordedAffinity b i v l hr F.val.val hF radius regularity clearance
        anchorCap visitorCap baseline fill q s.val x y := by
      apply Finset.sum_congr rfl
      intro s _
      have h := subperiodSplitRecordedAffinity_eq_remainder b i v l hr F.val.val hF radius regularity clearance
        anchorCap visitorCap baseline fill hl q s.val x y
      refine Eq.trans ?_ h.symm
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro m _
      rfl
    _ = _ := Finset.sum_coe_sort S
      (fun s ↦ subperiodSplitRecordedAffinity b i v l hr F.val.val hF radius regularity clearance
        anchorCap visitorCap baseline fill q s x y)

/-- Any two real diagonal restrictions dominated by the physical
densities give the affinity input used in the rectangle transport theorem. -/
theorem ofReal_affinity_le_canonicalSubperiodRecordedAffinity
    (hl : 0 < l) (q : ℝ) (x y : Torus b.side) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (f h : SubperiodRemainder b → ℝ) (hf : ∀ p, 0 ≤ f p) (hh : ∀ p, 0 ≤ h p)
    (hF : ∀ p, ENNReal.ofReal (ρ * f p) ≤ g q x x p)
    (hH : ∀ p, ENNReal.ofReal (ρ * h p) ≤ g q y y p) :
    ENNReal.ofReal ρ * ENNReal.ofReal
        (∫ p, Real.sqrt (f p * h p) ∂canonicalSubperiodRemainderReference b l hr v T) ≤
      canonicalSubperiodRecordedAffinity b v l hr radius regularity clearance anchorCap visitorCap
        baseline fill T q x y := by
  let μ := canonicalSubperiodRemainderReference b l hr v T
  let w (p : SubperiodRemainder b) := Real.sqrt ((ρ * f p) * (ρ * h p))
  have hw (p : SubperiodRemainder b) : w p = ρ * Real.sqrt (f p * h p) := by
    change Real.sqrt ((ρ * f p) * (ρ * h p)) = _
    rw [show (ρ * f p) * (ρ * h p) = ρ ^ 2 * (f p * h p) by ring,
      Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ]
  have hL : ENNReal.ofReal (∫ p, w p ∂μ) ≤ ∫⁻ p, ENNReal.ofReal (w p) ∂μ := by
    by_cases hI : Integrable w μ
    · exact (ofReal_integral_eq_lintegral_ofReal hI
        (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)).le
    · rw [integral_undef hI, ENNReal.ofReal_zero]
      exact bot_le
  calc
    _ = ENNReal.ofReal (∫ p, w p ∂μ) := by
      rw [← ENNReal.ofReal_mul hρ, show (fun p ↦ w p) = fun p ↦ ρ * Real.sqrt (f p * h p) from funext hw,
        integral_const_mul]
    _ ≤ ∫⁻ p, ENNReal.ofReal (w p) ∂μ := hL
    _ ≤ ∫⁻ p, (g q x x p * g q y y p) ^ (1 / 2 : ℝ) ∂μ := by
      apply lintegral_mono
      intro p
      have h₀ := mul_nonneg hρ (hf p)
      have h₁ := mul_nonneg hρ (hh p)
      change ENNReal.ofReal (Real.sqrt ((ρ * f p) * (ρ * h p))) ≤ _
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg h₀ h₁) (by norm_num),
        ENNReal.ofReal_mul h₀]
      exact ENNReal.rpow_le_rpow (mul_le_mul' (hF p) (hH p)) (by norm_num)
    _ = _ := lintegral_canonicalSubperiodGrouped_affinity_eq b l hr v T radius regularity clearance
      anchorCap visitorCap baseline fill hl q x y

end
end BoseEinstein
