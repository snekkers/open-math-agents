import SawinCMNormalizationAux
import SawinHeckeBoundAux
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The gamma-completed series is the Mellin transform of the sum of
the rescaled gamma densities weighted by the grouped ideal coefficients. -/

open MeasureTheory NumberField SawinHeckeAux SawinHeckeBoundAux SawinMellinAux Set
open scoped ENNReal NumberField

namespace SawinIdealMellinAux

variable (K : Type*) [Field K] [NumberField K]

/-- The normalized gamma kernel weighted by ideals, grouped by their norms. -/
noncomputable def idealKernel (χ : Ideal (𝓞 K) → ℂ) (A x : ℝ) : ℂ :=
  (x : ℂ) * ∑' n : ℕ,
    ((scaledGammaDensity (Module.finrank ℚ K) (A / ((n : ℝ) + 1)) x).toReal : ℂ) *
      groupedCoefficient K χ (n + 1)

private theorem measurable_idealKernel (χ : Ideal (𝓞 K) → ℂ) (A : ℝ) :
    Measurable (idealKernel K χ A) := by
  unfold idealKernel
  exact Complex.measurable_ofReal.mul (Measurable.tsum fun n =>
    (Complex.measurable_ofReal.comp
      (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _))).mul_const _)

set_option maxHeartbeats 750000 in
/-- The sum defining the weighted kernel has a convergent Mellin integral
throughout the half-plane of absolute convergence of the ideal series. -/
theorem idealKernel_hasMellin (χ : Ideal (𝓞 K) → ℂ) (hχ : ∀ I, ‖χ I‖ ≤ 1)
    {A : ℝ} (hA : 0 < A) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (idealKernel K χ A) s
      ((A : ℂ) ^ s * Complex.Gamma ((s + 1) / 2) ^ Module.finrank ℚ K *
        LSeries (groupedCoefficient K χ) s) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let d := Module.finrank ℚ K
  let c (n : ℕ) : ℝ := A / ((n : ℝ) + 1)
  let a (n : ℕ) : ℂ := groupedCoefficient K χ (n + 1)
  let b (n : ℕ) : ℝ := idealCount K (n + 1)
  let k (n : ℕ) : ℝ → ℝ≥0∞ := scaledGammaDensity d (c n)
  let G := Complex.Gamma ((s + 1) / 2) ^ d
  let term (n : ℕ) (x : ℝ) : ℂ := a n • ((x : ℂ) * ((k n x).toReal : ℂ))
  let f (n : ℕ) (x : ℝ) : ℂ := (x : ℂ) ^ (s - 1) • term n x
  let q (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
    (ENNReal.ofReal x * (ENNReal.ofReal (b n) * k n x)) *
      ENNReal.ofReal (x ^ (s.re - 1))
  have hc (n : ℕ) : 0 < c n := div_pos hA (by positivity)
  have hterm (n : ℕ) : HasMellin (term n) s (a n * ((c n : ℂ) ^ s * G)) := by
    have hΓ := scaledGammaDensity_hasMellin (d := d) (s := s)
      Module.finrank_pos (hc n) (show -1 < s.re by linarith)
    rw [← hΓ.2]
    exact hasMellin_const_smul hΓ.1 (a n)
  have hq (n : ℕ) : Measurable (q n) :=
    (measurable_id.ennreal_ofReal.mul
      (measurable_const.mul (Measure.measurable_rnDeriv _ _))).mul
      ((Real.continuous_rpow_const (by linarith : 0 ≤ s.re - 1)).measurable.ennreal_ofReal)
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖f n x‖ₑ ≤ q n x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
      with x hx
    have hx0 : 0 < x := hx
    have hcoeff : ‖a n‖ ≤ b n := norm_groupedCoefficient_le K χ hχ (n + 1)
    rw [← ofReal_norm]
    simp only [f, term, smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      Complex.sub_re, Complex.one_re, Complex.norm_real, Real.norm_of_nonneg hx0.le,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hx0.le _), ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_mul hx0.le]
    dsimp only [q]
    calc
      _ ≤ ENNReal.ofReal (x ^ (s.re - 1)) *
          (ENNReal.ofReal (b n) * (ENNReal.ofReal x * k n x)) :=
        mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff)
          (mul_le_mul_right ENNReal.ofReal_toReal_le _)) _
      _ = _ := by ac_rfl
  have hmass : (∑' n, ∫⁻ x, ‖f n x‖ₑ ∂μ) ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    calc
      _ ≤ ∑' n, ∫⁻ x, q n x ∂μ :=
        ENNReal.tsum_le_tsum fun n => lintegral_mono_ae (hbound n)
      _ = ∫⁻ x, ∑' n, q n x ∂μ := (lintegral_tsum fun n => (hq n).aemeasurable).symm
      _ ≤ _ := by
        simp only [q, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        exact lintegral_idealKernelMajorant_le K hA hs
  have hsum (x : ℝ) : (x : ℂ) ^ (s - 1) • idealKernel K χ A x = ∑' n, f n x := by
    calc
      _ = ∑' n, (x : ℂ) ^ (s - 1) * ((x : ℂ) * (((k n x).toReal : ℂ) * a n)) := by
        simp only [tsum_mul_left, smul_eq_mul]
        rfl
      _ = _ := tsum_congr fun n => by
        simp only [f, term, smul_eq_mul]
        ring
  have hpow : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (s - 1)) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact continuousOn_of_forall_continuousAt fun x hx =>
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hx))
  have hconv : MellinConvergent (idealKernel K χ A) s := by
    apply ((integral_idealKernelMajorant_le K hA hs).1).mono'
    · exact hpow.smul (measurable_idealKernel K χ A).aestronglyMeasurable
    · filter_upwards [ae_norm_idealKernel_le K χ hχ hA,
        ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx hpos
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.sub_re, Complex.one_re,
        mul_comm]
      exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hpos.le _)
  refine ⟨hconv, ?_⟩
  have hshift : (∑' n : ℕ, LSeries.term (groupedCoefficient K χ) s (n + 1)) =
      LSeries (groupedCoefficient K χ) s := by
    change _ = ∑' n, LSeries.term (groupedCoefficient K χ) s n
    rw [(groupedCoefficient_LSeriesSummable K χ hχ hs).tsum_eq_zero_add,
      LSeries.term_zero, zero_add]
  calc
    mellin (idealKernel K χ A) s = ∫ x, ∑' n, f n x ∂μ := by
      exact integral_congr_ae (ae_of_all _ hsum)
    _ = ∑' n, ∫ x, f n x ∂μ := integral_tsum (fun n => (hterm n).1.aestronglyMeasurable) hmass
    _ = ∑' n : ℕ, (A : ℂ) ^ s * G * LSeries.term (groupedCoefficient K χ) s (n + 1) := by
      apply tsum_congr
      intro n
      rw [show (∫ x, f n x ∂μ) = mellin (term n) s from rfl, (hterm n).2,
        LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
      have hscale : (c n : ℂ) ^ s = (A : ℂ) ^ s / ((n + 1 : ℕ) : ℂ) ^ s := by
        dsimp only [c]
        rw [← Nat.cast_add_one, Complex.ofReal_div,
          Complex.div_cpow_ofReal_nonneg hA.le (Nat.cast_nonneg _), Complex.ofReal_natCast]
      rw [hscale]
      change a n * ((A : ℂ) ^ s / ((n + 1 : ℕ) : ℂ) ^ s * G) =
        (A : ℂ) ^ s * G * (a n / ((n + 1 : ℕ) : ℂ) ^ s)
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    _ = _ := by rw [tsum_mul_left, hshift]

variable (F : Type*) [Field F] [NumberField F] [Algebra F K]

/-- The actual quadratic splitting weights give the completed relative
series as a Mellin transform on `1 < Re(s)`. -/
theorem relativeCompletedSeries_hasMellin {s : ℂ} (hs : 1 < s.re) :
    HasMellin (idealKernel F (SawinQuadraticEulerAux.quadraticIdealWeight F K)
      (SawinCMNormalizationAux.relativeScale F K)) s
      (SawinCMNormalizationAux.relativeCompletedSeries F K s) :=
  idealKernel_hasMellin F _ (SawinQuadraticEulerAux.norm_quadraticIdealWeight_le F K)
    (SawinCMNormalizationAux.relativeScale_pos F K) hs

/-- On the convergent half-plane, the same Mellin integral represents the
Dedekind zeta quotient with its exact relative gamma factor. -/
theorem relativeZetaQuotient_hasMellin [Algebra.IsQuadraticExtension F K]
    {s : ℂ} (hs : 1 < s.re) :
    HasMellin (idealKernel F (SawinQuadraticEulerAux.quadraticIdealWeight F K)
      (SawinCMNormalizationAux.relativeScale F K)) s
      ((SawinCMNormalizationAux.relativeScale F K : ℂ) ^ s *
        Complex.Gamma ((s + 1) / 2) ^ Module.finrank ℚ F *
        (dedekindZeta K s / dedekindZeta F s)) := by
  rw [← SawinCMNormalizationAux.relativeCompletedSeries_eq_zetaQuotient F K hs]
  exact relativeCompletedSeries_hasMellin K F hs

end SawinIdealMellinAux

#print axioms SawinIdealMellinAux.idealKernel_hasMellin
#print axioms SawinIdealMellinAux.relativeCompletedSeries_hasMellin
#print axioms SawinIdealMellinAux.relativeZetaQuotient_hasMellin
