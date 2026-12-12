import BoseEinstein.SparseProbeWarmCanonicalReference
import BoseEinstein.SparseProbeWarmOrientedBathBudget

/-! Sum the actual canonical bulk bath contact costs at a fixed common
root offset. -/

namespace BoseEinstein

open MeasureTheory MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

noncomputable section

private theorem sparseProbe_canonicalBulkMeshSum {C : Type*} [Fintype C] (T : Temperature)
    (k : ℕ) {u : ℝ} (hu : 0 < u) (hu₀ : 4 * u ^ 2 ≤ T.val⁻¹ / 2) (B : ℝ≥0∞)
    (loss : SparseProbeWarmCanonicalPiece k → Fin (sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2)) → C → ℝ≥0∞)
    (hLoss : ∀ p j c, loss p j c ≤ ENNReal.ofReal (u ^ 3) * B) :
    (∑ p, ∑ j, ∑ c, loss p j c) ≤ (Fintype.card C : ℝ≥0∞) *
      (ENNReal.ofReal (4 * u * ((halfPieces k : ℝ) * (T.val⁻¹ / 2))) * B) := by
  let m := sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2)
  let n := halfPieces k
  have hCard : Fintype.card (SparseProbeWarmCanonicalPiece k) = 2 * n := by simp [SparseProbeWarmCanonicalPiece, n]
  have hm := (sparseProbeWarmBathEvenMesh_bounds hu hu₀).2.2
  change (m : ℝ) ≤ 2 * (T.val⁻¹ / 2) / u ^ 2 at hm
  have hReal : ((2 * n * m : ℕ) : ℝ) * u ^ 3 ≤ 4 * u * ((halfPieces k : ℝ) * (T.val⁻¹ / 2)) := by
    push_cast
    have ha := (le_div_iff₀ (sq_pos_of_pos hu)).mp hm
    calc
      2 * (n : ℝ) * (m : ℝ) * u ^ 3 = (2 * (n : ℝ) * u) * ((m : ℝ) * u ^ 2) := by ring
      _ ≤ (2 * (n : ℝ) * u) * (2 * (T.val⁻¹ / 2)) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by unfold n; ring
  have hScale : ((2 * n * m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (u ^ 3) ≤
      ENNReal.ofReal (4 * u * ((halfPieces k : ℝ) * (T.val⁻¹ / 2))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hReal
  calc
    _ ≤ ∑ _p : SparseProbeWarmCanonicalPiece k, ∑ _j : Fin m, ∑ _c : C, ENNReal.ofReal (u ^ 3) * B :=
      Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun c _ ↦ hLoss p j c
    _ = (Fintype.card C : ℝ≥0∞) * (((2 * n * m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (u ^ 3) * B) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCard, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' hScale le_rfl)

set_option maxHeartbeats 3000000 in
/-- The actual bulk loss at a common fixed root offset is of order
`u*l` times the congestion cap and number of anchor cells. Its only
bath inputs are the common density cap and the actual one-path law. -/
theorem exists_sparseProbe_warmCanonicalBulkBathBudget {buffer R₀ : ℝ} (hBuffer : 0 < buffer) (hR₀ : 0 ≤ R₀) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {I : Type*} [Fintype I] (b : Box) (T : Temperature) (k : ℕ)
    (v : Interaction) (w : Torus b.side → ℝ) (q : ℝ≥0∞) [SFinite (canonicalStaticFieldTiltedLaw b v T w (-1))]
    {u H R : ℝ}, 0 < u → u ≤ 1 → 8 * u ^ 2 ≤ T.val⁻¹ / 2 → 1 ≤ H → 6 * H < b.side.val →
    0 ≤ R → R ≤ u * R₀ →
    let τ := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    8 * H ≤ τ →
    ∀ (origin : I → Point) (x : I → Torus b.side) (roots : I → CanonicalLoopSample b → Finset (Fin b.particles))
      (near : Set (Torus b.side × Torus b.side)) (M : ℕ),
    (∀ i l, dist (localTorusPositionProject b.side (origin i) l) (x i l) ≤ 3 * H / 2) →
    (∀ i old r, r ∈ roots i old → halfPieces k < rootedCycleLength old.1 r) →
    (∀ i old r, r ∈ roots i old → ∀ (d : Fin 2) l,
      dist (localTorusPositionProject b.side (origin i) l)
        (old.2.1.1 (sparseProbeWarmAnchorLabel b k d old r) l) ≤ 3 * H / 2) →
    let m := sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2)
    ∀ (density : SparseProbeWarmCanonicalPiece k → Fin m → Torus b.side → ℝ≥0∞),
    (∀ p j, Measurable (density p j)) →
    (∀ p j, SFinite ((volume : Measure (Torus b.side)).withDensity (density p j))) →
    ∀ (A B : ℝ≥0∞),
    (∀ p j (center : I → Torus b.side), (∀ i, torusDistance b.side (localTorusPositionProject b.side (origin i))
      (center i) ≤ 6 * H) → ∀ z, ∑ i, density p j (z + center i) ≤ A) →
    (∀ p j,
      let a := sparseProbePhaseMeshTime m j.castSucc
      let d := sparseProbePhaseMeshBathSuffix j
      let t := sparseProbeBathBinDuration T a d
      sparseProbeBathIntensity b v T w q (sparseProbeWarmCanonicalBathBranch p) a d ≤ B •
        (sparseProbeFreeBathLaw b.side t (density p j) false + sparseProbeFreeBathLaw b.side t (density p j) true)) →
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    let active (p : SparseProbeWarmCanonicalPiece k) (c : SparseProbeAnchorOffset H) (i : I) (old : CanonicalLoopSample b) :=
      sparseProbeRetainedAnchorCell (roots i old) (fun _ ↦ old.2.1.1)
        (fun d ↦ sparseProbeWarmAnchorLabel b k d old) (fun i ↦ sparseProbeRelativeAnchorCell b.side H (origin i) c) near M p.1 i
    let loss (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) (c : SparseProbeAnchorOffset H) :=
      if buffer < τ * (sparseProbeWarmCanonicalBathBinStart p j : ℝ) then
        ∑ i, q * ∫⁻ old, ∑ r ∈ active p c i old, sparseProbeWarmCanonicalBinContact b T k r p j R (old, x i) ∂μ
      else 0
    (∑ p, ∑ j, ∑ c, loss p j c) ≤ ENNReal.ofReal ((5 * H) ^ 3) *
      (ENNReal.ofReal (4 * u * τ) * ((M : ℝ≥0∞) * (B * (A * K)))) := by
  obtain ⟨P, hP, hMajor⟩ := exists_sparseProbeWarmCanonicalBinPath_le_reference hBuffer
  obtain ⟨K, hK, hCell⟩ := exists_sparseProbe_warmOrientedCellBinBathBudget hR₀ (Γ := 3) (by norm_num)
  refine ⟨P * K, ENNReal.mul_ne_top hP hK, ?_⟩
  intro I _ b T k v w q _ u H R hu hu₁ hMesh hH hSide hR hRadius τ hSpeed origin x roots near M hx hLong hGuard
    m density hD hSF A B hCap hBath μ active loss
  have hMesh₄ : 4 * u ^ 2 ≤ T.val⁻¹ / 2 := by nlinarith only [hMesh, sq_nonneg u]
  let E := (M : ℝ≥0∞) * (B * (A * (P * K)))
  have hLocal (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) (c : SparseProbeAnchorOffset H) :
      loss p j c ≤ ENNReal.ofReal (u ^ 3) * E := by
    by_cases hBulk : buffer < τ * (sparseProbeWarmCanonicalBathBinStart p j : ℝ)
    · have := hSF p j
      let a := sparseProbePhaseMeshTime m j.castSucc
      let d := sparseProbePhaseMeshBathSuffix j
      let branch := sparseProbeWarmCanonicalBathBranch p
      let cell (i : I) := sparseProbeRelativeAnchorCell b.side H (origin i) c
      let P' (i : I) (old : CanonicalLoopSample b) (r : Fin b.particles) :=
        Bridge.law.map (fun β ↦ sparseProbeWarmCanonicalBinPath b T k r p j (old, x i, β))
      let R' (i : I) := sparseProbeWarmCanonicalBinReference b.side τ p j (origin i) c (x i)
      let S := sparseProbeWarmCanonicalBinReference b.side τ p j (0 : Point) c (0 : Torus b.side)
      have hRefInc := sparseProbeWarmCanonicalBinReference_microscopic b.side T hu hMesh₄ p j (0 : Point) c (0 : Torus b.side)
      have hTime : sparseProbeBathBinDuration T a d ≤ u ^ 2 := by
        rw [sparseProbeBathBinDuration_uniformPhase T j]
        have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
        have hlo := (sparseProbeWarmBathEvenMesh_bounds hu hMesh₄).2.1
        exact (div_le_iff₀ hm).mpr (by
          have h := (div_le_iff₀ (sq_pos_of_pos hu)).mp hlo
          linarith only [h])
      have hCap' := hCap p j (fun i ↦ localTorusPositionProject b.side (R' i).center)
        (fun i ↦ sparseProbeWarmCanonicalBinReference_near b.side τ p j hH (origin i) c (x i) (hx i))
      have hMajor' (i : I) (old : CanonicalLoopSample b) (r : Fin b.particles) (hr : r ∈ active p c i old) :
          P' i old r ≤ P • (R' i).law b.side := by
        have h := Finset.mem_filter.mp hr
        have hRoot := (mem_sparseProbeGoodRoots.mp h.1).1
        exact hMajor b T k hu hu₁ hMesh hH hSide hSpeed old r (hLong i old r hRoot) p j (origin i) c (x i)
          hBulk (hx i) (hGuard i old r hRoot p.1) h.2
      have hBound := hCell b v T w q branch a d hu hR hRadius hTime k roots p.1 cell near M P'
        (fun i ↦ (R' i).center) S.startVariance S.incrementVariance S.bridgeScale hRefInc.1 hRefInc.2 S.reverse
        (hD p j) A B P hP hCap' (hBath p j) (fun i old r hr ↦ hMajor' i old r hr)
      dsimp only [loss]
      rw [ite_eq_left hBulk]
      have hCost (i : I) (old : CanonicalLoopSample b) (r : Fin b.particles) :
          sparseProbeWarmCanonicalBinContact b T k r p j R (old, x i) =
            ∫⁻ γ, ∑ h : Fin b.particles, (sparseProbeBinContact b.side R).indicator 1
              (γ, sparseProbeBathBin b T branch a d h old) ∂P' i old r := by
        let F (γ : ConfigurationPath 1 b.side) : ℝ≥0∞ := ∑ h : Fin b.particles,
          (sparseProbeBinContact b.side R).indicator 1 (γ, sparseProbeBathBin b T branch a d h old)
        have hF : Measurable F := Finset.measurable_sum _ fun h _ ↦
          (measurable_const.indicator (measurableSet_sparseProbeBinContact b.side R)).comp (measurable_id.prodMk measurable_const)
        have hP' : Measurable (fun β ↦ sparseProbeWarmCanonicalBinPath b T k r p j (old, x i, β)) :=
          (measurable_sparseProbeWarmCanonicalBinPath b T k r p j).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        exact (lintegral_map hF hP').symm
      simp_rw [hCost]
      exact hBound.trans_eq (by unfold E; ac_rfl)
    · dsimp only [loss]
      rw [ite_eq_right hBulk]
      exact bot_le
  have hCount : (Fintype.card (SparseProbeAnchorOffset H) : ℝ≥0∞) ≤ ENNReal.ofReal ((5 * H) ^ 3) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (card_sparseProbeAnchorOffset_le hH)
  exact (sparseProbe_canonicalBulkMeshSum T k hu hMesh₄ E loss hLocal).trans (mul_le_mul' hCount le_rfl)

end
end BoseEinstein
