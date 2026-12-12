import BoseEinstein.SparseProbeBoundedQuarterMeshBudget
import BoseEinstein.SparseProbeBoundedQuarterRepeatedSupply

/-! From the physical coarse occupation and loss estimates to a positive quarter density. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option maxHeartbeats 1600000 in
/-- In the subperiod regime, a balanced coarse occupation floor gives a
positive density in the active quarter cells when discards and bath loss
each use at most one quarter of the coarse supply floor. The tilt stays
fixed on the full balanced list throughout the replanting comparisons. -/
theorem exists_sparseProbeQuarterActiveDensity_bounded_of_coarseLosses
    {C : ℝ≥0∞} (hC : C ≠ ∞) {ν a A δ : ℝ}
    (hν : ν < 1) (ha : 0 < a) (hA : 0 < A) (hδ : 0 < δ) :
    ∃ density ε₀ : ℝ, 0 < density ∧ 0 < ε₀ ∧
      ∀ (b : Box) (v : BoundedRepulsion) (T : Temperature)
        {m : ℕ} (_hm : 0 < m) (S : Finset (Child m)) {ε μ l t R K : ℝ},
      0 ≤ ε → ε ≤ ε₀ → 0 < l → ∀ ht : 0 < t, l + t = T.val⁻¹ / 2 →
      let radius := torusMeshWidth b.side m
      let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
      let f := inner.indicator (fun _ ↦ (1 : ℝ))
      let w := fun x ↦ (ε / radius ^ 2) * f x
      radius ≤ K → 4 * K < b.side.val → t ≤ 4 * K ^ 2 →
      0 < R → a * R ^ 2 ≤ t → t ≤ A * R ^ 2 → t + t ≤ b.side.val ^ 2 →
      SparseTorusGrowth b.side (fun i : S ↦ torusMeshCenter b.side i.val) radius K C ν →
      ∀ (j : Fin (b.particles + 1)),
        staticFieldMaxSectorRatio b (.bounded v) T f (-(ε / radius ^ 2)) μ =
          staticFieldSectorRatio b (.bounded v) T f (-(ε / radius ^ 2)) μ j →
      let B := b.withParticles j
      ∀ {I : Type*} [Fintype I] (home : Child m → I) (D : I → Set (Torus b.side)),
        (∀ k, MeasurableSet (D k)) → Pairwise (fun i j ↦ Disjoint (D i) (D j)) →
      ∀ copies : ℕ, (∀ k, (S.filter (fun i ↦ home i = k)).card = copies) →
      ∀ (pass : (τ σ : Equiv.Perm (Fin B.particles)) → (root : Fin B.particles) →
          Child m → Set (SubperiodFrozenMarkSample B (Frozen root))),
        (∀ τ σ root i, i ∈ S → MeasurableSet (pass τ σ root i)) →
        (∀ τ σ root i, i ∈ S → ∀ p ∈ pass τ σ root i,
          p.1.2 ⟨root, by simp⟩ ∈ D (home i) →
          ∀ x ∈ sparseProbeCell B.side i (1 / 4), ∀ d : Fin 2,
            torusDistance B.side (staticProbeRootAnchor B τ σ root p.1.1.1.1 d) x ≤ 4 * R) →
      let source : QuarterRetainedOldTest B (m := m) :=
        fun _ _ root i ↦ staticProbeRootProbeIndicator B root (D (home i))
      let kept : QuarterRetainedOldTest B (m := m) :=
        fun τ σ root i ↦ (pass τ σ root i).indicator (source τ σ root i)
      let rejected : QuarterRetainedOldTest B (m := m) :=
        fun τ σ root i ↦ (pass τ σ root i)ᶜ.indicator (source τ σ root i)
      let base := (S.card : ℝ) * R ^ 3
      let vol := (radius / 4) ^ 3
      ENNReal.ofReal (δ * (Fintype.card I : ℝ) * R ^ 3) ≤
        (∫⁻ x in ⋃ k, D k, canonicalStaticFieldCutOneBodyDensity B (.bounded v) T w (-1) x) →
      quarterRetainedRootMean B (.bounded v) T l ht S w rejected (fun _ _ _ _ _ ↦ 1) ≤
        ENNReal.ofReal (δ / 4 * base) →
      quarterRetainedRootMean B (.bounded v) T l ht S w kept
        (fun τ σ root i e ↦ ENNReal.ofReal (boundedQuarterCenteredBathLoss B v t τ σ root i e)) ≤
        ENNReal.ofReal (δ / 4 * base * vol) →
      sparseProbeQuarterActiveDensity b (.bounded v) T S ε μ density := by
  obtain ⟨c, F, hc, hF, hInsert⟩ := exists_sparseProbeQuarterActiveDensity_bounded_of_meshBudget hC hν ha hA
  let density := c * δ / 4
  let ε₀ := (4 * (F + 1))⁻¹
  refine ⟨density, ε₀, by positivity, by positivity, ?_⟩
  intro b v T m hm S ε μ l t R K hε hε₀ hl ht hClock radius inner f w hRK hSide hTK hR haR hAR hRoom hGrowth
    j hj B I _ home D hD hDisj copies hCopies pass hPass hNear source kept rejected base vol hSource hReject hBath
  have hZ := boundedPartitionFunction_pos b v T
  have hSourceMeas (τ σ root i) (_ : i ∈ S) : Measurable (source τ σ root i) :=
    measurable_staticProbeRootProbeIndicator B root (hD (home i))
  have hKeptMeas (τ σ root i) (hi : i ∈ S) : Measurable (kept τ σ root i) :=
    (hSourceMeas τ σ root i hi).indicator (hPass τ σ root i hi)
  have hKept₁ (τ σ root i) (_ : i ∈ S) (p) : kept τ σ root i p ≤ 1 := by
    by_cases hp : p ∈ pass τ σ root i
    · change (pass τ σ root i).indicator (source τ σ root i) p ≤ 1
      rw [indicator_of_mem hp]
      exact indicator_le (fun _ _ ↦ le_rfl) _
    · exact (indicator_of_notMem hp _).le.trans zero_le_one
  have hKeptNear (τ σ root i) (hi : i ∈ S) (p) (hp : kept τ σ root i p ≠ 0) :
      ∀ x ∈ sparseProbeCell B.side i (1 / 4), ∀ d : Fin 2,
        torusDistance B.side (staticProbeRootAnchor B τ σ root p.1.1.1.1 d) x ≤ 4 * R := by
    have hP : p ∈ pass τ σ root i := by
      by_contra h
      exact hp (indicator_of_notMem h _)
    have hIn : p.1.2 ⟨root, by simp⟩ ∈ D (home i) := by
      by_contra h
      apply hp
      exact (indicator_of_mem hP _).trans (indicator_of_notMem h _)
    exact hNear τ σ root i hi p hP hIn
  refine hInsert b v T hZ hm S hε hl ht hClock hRK hSide hTK hR haR hAR hRoom hGrowth
    j hj kept hKeptMeas hKept₁ hKeptNear ?_
  have hw : Measurable w := measurable_const.mul
    (measurable_const.indicator (measurableSet_coldProbeHalfRegion _ _ _ _))
  have hwM (x : Torus b.side) : |w x| ≤ ε / radius ^ 2 := by
    by_cases hx : x ∈ inner
    · simp [w, f, hx, abs_of_nonneg (div_nonneg hε (sq_nonneg radius))]
    · simpa [w, f, hx] using div_nonneg hε (sq_nonneg radius)
  have hCard : S.card = Fintype.card I * copies := by
    rw [Finset.card_eq_sum_card_fiberwise (f := home) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    simp [hCopies]
  let W := quarterRetainedRootMean B (.bounded v) T l ht S w kept
  let one : QuarterRetainedExteriorWeight B (m := m) := fun _ _ _ _ _ ↦ 1
  have hWhole : ENNReal.ofReal (δ * base) ≤
      quarterRetainedRootMean B (.bounded v) T l ht S w source one := by
    rw [quarterRetainedRootMean_balanced_eq_coarseCutMass B (.bounded v) T
      (boundedPartitionFunction_pos B v T) hl ht hClock S home D hD hDisj copies hCopies hw hwM]
    refine ((mul_le_mul' (le_refl (a := (copies : ℝ≥0∞))) hSource)).trans_eq' ?_
    rw [← ENNReal.ofReal_natCast copies, ← ENNReal.ofReal_mul (Nat.cast_nonneg copies)]
    congr 1
    simp only [base, hCard, Nat.cast_mul]
    ring
  have hSplit := quarterRetainedRootMean_thin_add_compl B (.bounded v) T l ht S w source one pass
    hSourceMeas (fun _ _ _ _ _ ↦ measurable_const) hPass
  have hBase : 0 ≤ base := by dsimp only [base]; positivity
  have hKept : ENNReal.ofReal (3 * δ / 4 * base) ≤ W one := by
    have h := hWhole.trans (hSplit.symm.le.trans (add_le_add (le_refl (a := W one)) hReject))
    have h' := tsub_le_iff_right.mpr h
    rw [← ENNReal.ofReal_sub _ (by positivity : 0 ≤ δ / 4 * base)] at h'
    convert h' using 2
    ring
  have hVol : 0 ≤ vol := by
    have hRadius : 0 < radius := div_pos b.side.property (Nat.cast_pos.mpr hm)
    dsimp only [vol]
    positivity
  have hE : F * ε ≤ 1 / 4 := by
    have hDen : 0 < 4 * (F + 1) := by positivity
    have h₁ : ε * (4 * (F + 1)) ≤ 1 := (le_div_iff₀ hDen).mp (by simpa only [one_div] using hε₀)
    nlinarith only [h₁, hε]
  let g := ENNReal.ofReal (c / R ^ 3)
  have hGain : ENNReal.ofReal ((c / R ^ 3) * ((3 / 4) * vol) * (3 * δ / 4 * base)) ≤
      g * ENNReal.ofReal ((1 - F * ε) * vol) * W one := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith only [hE]) hVol))) hKept
  have hLoss : g * W (fun τ σ root i e ↦ ENNReal.ofReal (boundedQuarterCenteredBathLoss B v t τ σ root i e)) ≤
      ENNReal.ofReal ((c / R ^ 3) * (δ / 4 * base * vol)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl hBath
  refine le_trans ?_ (tsub_le_tsub hGain hLoss)
  rw [← ENNReal.ofReal_sub _ (by positivity), volume_real_coldProbeQuarterCells b.side hm S]
  apply ENNReal.ofReal_le_ofReal
  have hCancel : c / R ^ 3 * base = c * S.card := by
    dsimp only [base]
    field_simp [hR.ne']
  change density * ((S.card : ℝ) * vol) ≤
    (c / R ^ 3) * (3 / 4 * vol) * (3 * δ / 4 * base) - (c / R ^ 3) * (δ / 4 * base * vol)
  rw [show (c / R ^ 3) * (3 / 4 * vol) * (3 * δ / 4 * base) - (c / R ^ 3) * (δ / 4 * base * vol) =
    (5 / 16 * δ) * (c / R ^ 3 * base) * vol by ring, hCancel]
  dsimp only [density]
  nlinarith only [show 0 ≤ c * δ * (S.card : ℝ) * vol by positivity]

end
end BoseEinstein
