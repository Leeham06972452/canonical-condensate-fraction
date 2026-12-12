import BoseEinstein.WarmTransportUnaryClearanceError

/-! The warm angle-free one-site bounds use constants chosen before the physical box. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

/-- Passing a fixed fraction of the terminal measure gives the corresponding
Lebesgue volume, with no factor depending on the ambient torus. -/
theorem volumeReal_ge_of_terminalEndpointMeasure (L : SideLength) {U G : Set (Torus L)}
    (hG : MeasurableSet G) (hGU : G ⊆ U) {r d η : ℝ} (hr : 0 < r) (hd : 0 < d) (hη : 0 ≤ η)
    (hVolume : d * r ^ 3 ≤ (volume : Measure (Torus L)).real U)
    (hPermitted : η ≤ (terminalEndpointMeasure volume U G).toReal) :
    (η * d) * r ^ 3 ≤ (volume : Measure (Torus L)).real G := by
  let μ : Measure (Torus L) := volume
  have hPos : 0 < μ.real U := (by positivity : 0 < d * r ^ 3).trans_le hVolume
  have hRatio : (terminalEndpointMeasure μ U G).toReal = μ.real G / μ.real U := by
    rw [terminalEndpointMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hG,
      inter_eq_left.mpr hGU, ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def, measureReal_def,
      div_eq_mul_inv, mul_comm]
  have h := (le_div_iff₀ hPos).mp (hRatio ▸ hPermitted)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hVolume hη).trans h

set_option maxHeartbeats 1700000 in
/-- The envelope constant is chosen using only the dimensionless time
band, direct Gaussian fraction, and permitted-volume lower bound. The
same constant applies to all whole-period closed physical branches. -/
theorem exists_uniform_warmRootFixedUnaryEnvelope {a b₀ η v₀ : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hη : 0 < η) (hv₀ : 0 < v₀) :
    ∃ M > 0, ∀ (b : Box) (k : ℕ) (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
      [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
      (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm),
      let τ := s.armDuration.val
      0 < r → a * r ^ 2 ≤ τ → τ ≤ b₀ * r ^ 2 → τ ≤ b.side.val ^ 2 →
      ∀ (z : s.OpenRootFreezeRecord t.root t.frozen) (fixed : Finset s.Active) (G : Set (Torus b.side)),
      let K := s.warmTransportRootArmKernel t v r reg clearance cap visitors fill z
      let F := s.warmRootFixedUnaryWeight t v r reg clearance cap visitors fill fixed z
      let anchor := fun d ↦ s.rootRecordAnchor t d z
      MeasurableSet G → G ⊆ deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance →
      v₀ * r ^ 3 ≤ (volume : Measure (Torus b.side)).real G →
      (∀ d x, x ∈ G → torusDistance b.side (anchor d) x ≤ 4 * r ∧
        ENNReal.ofReal η * deletionArmDirectGaussian τ (torusLocalPosition b.side (anchor d) x) ≤ K d x) →
      Integrable F volume ∧ 0 < ∫ x, F x ∧
        ∀ x, deletionNormalizedDensity volume F x ≤ M / r ^ 3 := by
  obtain ⟨c, C, hc, hC, hScale⟩ := exists_deletionArmKernel_scale_bounds ha hb₀ hη
  refine ⟨C ^ 2 / (v₀ * c ^ 2), by positivity, ?_⟩
  intro b k s t hExt hArm v r reg clearance cap visitors fill τ hr hTime hTime' hSide z fixed G K F anchor hG hA hVol hLow
  have hKB (d : Fin 2) := hScale b.side hr hTime hTime' hSide (anchor d) G (K d)
    (s.warmTransportRootArmKernel_le_free t v r reg clearance cap visitors fill z d)
    (fun x hx _ ↦ by
      let a := torusLocalPosition b.side (anchor d) x
      refine ⟨a, ?_, (hLow d x hx).2⟩
      have hNorm := norm_torusLocalPosition b.side (anchor d) x
      change ‖a‖ = _ at hNorm
      rw [EuclideanSpace.norm_eq] at hNorm
      simp only [Real.norm_eq_abs, sq_abs] at hNorm
      rw [← hNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))])
  let A := deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance
  have hEq : F = deletionTerminalPairedSummand b.side A K := by
    funext x
    change A.indicator (fun y ↦ (K 0 y * K 1 y).toReal) x = A.indicator (fun y ↦ ∏ d, (K d y).toReal) x
    apply congrArg (fun f : Torus b.side → ℝ ↦ A.indicator f x)
    funext y
    rw [Fin.prod_univ_two, ENNReal.toReal_mul]
  rw [hEq]
  exact deletionTerminalPairedSummand_normalized_le b.side K
    (s.measurable_warmTerminalRootArmKernel_at t v r reg clearance cap visitors fill z) A G
    (measurableSet_deletionRetainedFixedAllowed b.side fixed _ _) hG hA hr hC hc hv₀ hVol
    (fun d ↦ (hKB d).1) (fun d x hx ↦ (hKB d).2 x hx (hLow d x hx).1)

end
end BoseEinstein
