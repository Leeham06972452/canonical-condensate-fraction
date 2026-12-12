import BoseEinstein.WarmTransportPhysicalUnaryLower

/-! The lower constant is fixed before the warm physical box,
interaction, stitch, held record or route. -/
namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000

/-- Uniform inverse-site-volume lower for the actual normalized unary,
with the lower constant depending only on the time band and direct
Gaussian fraction. -/
theorem exists_uniform_warmRootFixedUnaryLower {a b₀ η : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hη : 0 < η) :
    ∃ c > 0, ∀ (b : Box) (k : ℕ) (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
      [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
      (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm),
      let τ := s.armDuration.val
      0 < r → a * r ^ 2 ≤ τ → τ ≤ b₀ * r ^ 2 → τ ≤ b.side.val ^ 2 →
      ∀ (z : s.OpenRootFreezeRecord t.root t.frozen) (fixed : Finset s.Active) (x : Torus b.side),
      let F := s.warmRootFixedUnaryWeight t v r reg clearance cap visitors fill fixed z
      let K := s.warmTransportRootArmKernel t v r reg clearance cap visitors fill z
      (0 < ∫ y, F y) →
      x ∈ deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance →
      (∀ d, torusDistance b.side (s.rootRecordAnchor t d z) x ≤ 4 * r ∧
        ENNReal.ofReal η * deletionArmDirectGaussian τ (torusLocalPosition b.side (s.rootRecordAnchor t d z) x) ≤ K d x) →
      c / r ^ 3 ≤ deletionNormalizedDensity volume F x := by
  obtain ⟨c, C, hc, hC, hScale⟩ := exists_deletionArmKernel_scale_bounds ha hb₀ hη
  refine ⟨c ^ 2 / C, by positivity, ?_⟩
  intro b k s t hExt hArm v r reg clearance cap visitors fill τ hr hTime hTime' hSide z fixed x F K hPos hx hLow
  have hKB (d : Fin 2) := hScale b.side hr hTime hTime' hSide (s.rootRecordAnchor t d z) {x} (K d)
    (s.warmTransportRootArmKernel_le_free t v r reg clearance cap visitors fill z d)
    (fun y hy _ ↦ by
      rw [mem_singleton_iff.mp hy]
      let w := torusLocalPosition b.side (s.rootRecordAnchor t d z) x
      refine ⟨w, ?_, (hLow d).2⟩
      have hNorm := norm_torusLocalPosition b.side (s.rootRecordAnchor t d z) x
      change ‖w‖ = _ at hNorm
      rw [EuclideanSpace.norm_eq] at hNorm
      simp only [Real.norm_eq_abs, sq_abs] at hNorm
      rw [← hNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))])
  let A := deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance
  have hEq : F = deletionTerminalPairedSummand b.side A K := by
    funext y
    change A.indicator (fun q ↦ (K 0 q * K 1 q).toReal) y =
      A.indicator (fun q ↦ ∏ d, (K d q).toReal) y
    apply congrArg (fun u : Torus b.side → ℝ ↦ A.indicator u y)
    funext q
    rw [Fin.prod_univ_two, ENNReal.toReal_mul]
  rw [hEq] at hPos ⊢
  exact deletionTerminalPairedSummand_normalized_ge_of_mass b.side K
    (s.measurable_warmTerminalRootArmKernel_at t v r reg clearance cap visitors fill z)
    A (measurableSet_deletionRetainedFixedAllowed b.side fixed _ _) hr hC hc (fun d ↦ (hKB d).1)
    (s.integral_warmTransportRootArmKernel_toReal_le_one t v r reg clearance cap visitors fill z 0)
    hPos x hx (fun d ↦ (hKB d).2 x (mem_singleton x) (hLow d).1)

end
end BoseEinstein
