import SawinDedekindAux
import SawinHeckeAux
import SawinMellinAux

/-! Uniform bounds for grouped ideal weights and an explicit moment bound
for the gamma-kernel majorant in the relative class-number argument. -/

open MeasureTheory NumberField SawinHeckeAux SawinMellinAux Set
open scoped ENNReal NumberField

namespace SawinHeckeBoundAux

variable (K : Type*) [Field K] [NumberField K]

private theorem norm_idealCount_term_eq_re (σ : ℝ) (n : ℕ) :
    ‖LSeries.term (fun n => (idealCount K n : ℂ)) (σ : ℂ) n‖ =
      (LSeries.term (fun n => (idealCount K n : ℂ)) (σ : ℂ) n).re := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [LSeries.norm_term_eq, if_neg hn, LSeries.term_of_ne_zero hn]
    simp only [RCLike.norm_natCast, Complex.ofReal_re]
    rw [← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
      ← Complex.ofReal_natCast (idealCount K n), ← Complex.ofReal_div, Complex.ofReal_re]

private theorem tsum_norm_idealCount_eq_dedekindZeta {σ : ℝ} (hσ : 1 < σ) :
    (∑' n, ‖LSeries.term (fun n => (idealCount K n : ℂ)) (σ : ℂ) n‖) =
      (dedekindZeta K (σ : ℂ)).re := by
  change _ = (∑' n, LSeries.term (fun n => (idealCount K n : ℂ)) (σ : ℂ) n).re
  rw [Complex.re_tsum (idealCount_LSeriesSummable K (by simpa using hσ))]
  exact tsum_congr (norm_idealCount_term_eq_re K σ)

/-- For a half-plane to the right of a real `σ > 1`, the same real Dedekind
zeta value majorizes the entire sum of absolute values. -/
theorem tsum_norm_groupedCoefficient_le_dedekindZeta (χ : Ideal (𝓞 K) → ℂ)
    (hχ : ∀ I, ‖χ I‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) {s : ℂ} (hσs : σ ≤ s.re) :
    (∑' n, ‖LSeries.term (groupedCoefficient K χ) s n‖) ≤ (dedekindZeta K (σ : ℂ)).re := by
  have hSeries := groupedCoefficient_LSeriesSummable K χ hχ (hσ.trans_le hσs)
  have hCount := idealCount_LSeriesSummable K (s := (σ : ℂ)) (by simpa using hσ)
  rw [← tsum_norm_idealCount_eq_dedekindZeta K hσ]
  refine hSeries.norm.tsum_le_tsum (fun n => ?_) hCount.norm
  exact (LSeries.norm_term_le s (by simpa using norm_groupedCoefficient_le K χ hχ n)).trans
    (LSeries.norm_term_le_of_re_le_re _ (by simpa using hσs) n)

/-- A zeta-power bound for the weighted Dirichlet series, uniform in
the imaginary part of the argument. -/
theorem norm_groupedCoefficient_LSeries_le_riemannZeta_pow (χ : Ideal (𝓞 K) → ℂ)
    (hχ : ∀ I, ‖χ I‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) {s : ℂ} (hσs : σ ≤ s.re) :
    ‖LSeries (groupedCoefficient K χ) s‖ ≤
      (riemannZeta (σ : ℂ)).re ^ Module.finrank ℚ K := by
  exact (norm_tsum_le_tsum_norm
    (groupedCoefficient_LSeriesSummable K χ hχ (hσ.trans_le hσs)).norm).trans
      ((tsum_norm_groupedCoefficient_le_dedekindZeta K χ hχ hσ hσs).trans
        (SawinDedekindAux.dedekindZeta_re_le_riemannZeta_re_pow K hσ))

/-- The shifted, rescaled coefficient sum is exactly the real Dedekind zeta
value times the scale factor. -/
theorem idealCount_scaled_sum_eq {A σ : ℝ} (hA : 0 ≤ A) (hσ : 1 < σ) :
    (∑' n : ℕ, ENNReal.ofReal (idealCount K (n + 1) : ℝ) *
      ENNReal.ofReal ((A / ((n : ℝ) + 1)) ^ σ)) =
        ENNReal.ofReal (A ^ σ * (dedekindZeta K (σ : ℂ)).re) := by
  let f n := ‖LSeries.term (fun n => (idealCount K n : ℂ)) (σ : ℂ) n‖
  have hf : Summable f := (idealCount_LSeriesSummable K (by simpa using hσ)).norm
  have hShift : Summable (fun n : ℕ => f (n + 1)) := (summable_nat_add_iff 1).2 hf
  have hShiftEq :
      (∑' n : ℕ, f (n + 1)) = (dedekindZeta K (σ : ℂ)).re := by
    rw [← tsum_norm_idealCount_eq_dedekindZeta K hσ]
    change _ = ∑' n, f n
    rw [hf.tsum_eq_zero_add]
    simp [f]
  have hterm (n : ℕ) :
      ENNReal.ofReal (idealCount K (n + 1) : ℝ) * ENNReal.ofReal ((A / ((n : ℝ) + 1)) ^ σ) =
        ENNReal.ofReal (A ^ σ * f (n + 1)) := by
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), Real.div_rpow hA (by positivity)]
    dsimp only [f]
    rw [LSeries.norm_term_eq, if_neg (Nat.succ_ne_zero n), Complex.ofReal_re]
    simp only [RCLike.norm_natCast, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  simp only [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun _ => mul_nonneg (Real.rpow_nonneg hA _) (norm_nonneg _)) (hShift.mul_left _),
    tsum_mul_left, hShiftEq]

/-- The gamma-kernel majorant has the explicit real Mellin moment bound
obtained by replacing Dedekind zeta with the degree-th power of Riemann zeta. -/
theorem idealCount_majorant_moment_le {A σ : ℝ} (hA : 0 ≤ A) (hσ : 1 < σ) :
    moment (dirichletMajorant (Module.finrank ℚ K) A
      (fun n => ENNReal.ofReal (idealCount K (n + 1) : ℝ))) σ ≤
      ENNReal.ofReal (A ^ σ * (riemannZeta (σ : ℂ)).re ^ Module.finrank ℚ K *
        Real.Gamma ((σ + 1) / 2) ^ Module.finrank ℚ K) := by
  rw [dirichletMajorant_moment _ hA _ (by linarith), idealCount_scaled_sum_eq K hA hσ]
  have hζ : 0 ≤ (dedekindZeta K (σ : ℂ)).re := by
    rw [← tsum_norm_idealCount_eq_dedekindZeta K hσ]
    exact tsum_nonneg (fun _ => norm_nonneg _)
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hA _) hζ)]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (SawinDedekindAux.dedekindZeta_re_le_riemannZeta_re_pow K hσ) (Real.rpow_nonneg hA _))
      (pow_nonneg (Real.Gamma_pos_of_pos (by linarith)).le _))

private theorem measurable_idealCountMajorantDensity (A : ℝ) :
    Measurable (dirichletMajorantDensity (Module.finrank ℚ K) A
      (fun n => ENNReal.ofReal (idealCount K (n + 1) : ℝ))) :=
  Measurable.tsum (fun _ => measurable_const.mul (Measure.measurable_rnDeriv _ _))

/-- The real majorant for the weighted kernel in the Mellin convention. -/
noncomputable def idealKernelMajorant (A x : ℝ) : ℝ :=
  x * (dirichletMajorantDensity (Module.finrank ℚ K) A
    (fun n => ENNReal.ofReal (idealCount K (n + 1) : ℝ)) x).toReal

/-- The norm of the weighted kernel is bounded by the Dedekind density
with the factor of `x` required by the Mellin convention. -/
theorem ae_norm_idealKernel_le (χ : Ideal (𝓞 K) → ℂ) (hχ : ∀ I, ‖χ I‖ ≤ 1)
    {A : ℝ} (hA : 0 < A) :
    ∀ᵐ (x : ℝ) ∂volume.restrict (Ioi (0 : ℝ)),
      ‖(x : ℂ) * ∑' n : ℕ,
        ((scaledGammaDensity (Module.finrank ℚ K) (A / ((n : ℝ) + 1)) x).toReal : ℂ) *
          groupedCoefficient K χ (n + 1)‖ ≤
      idealKernelMajorant K A x := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hMoment := idealCount_majorant_moment_ne_top K hA.le (s := 2) (by norm_num)
  filter_upwards [ae_norm_tsum_scaledGammaDensity_le hd hA
    (fun n => groupedCoefficient K χ (n + 1)) (fun n => (idealCount K (n + 1) : ℝ))
    (fun n => norm_groupedCoefficient_le K χ hχ (n + 1)) (by norm_num) hMoment,
    ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx hxpos
  have hx0 : 0 ≤ x := le_of_lt hxpos
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0]
  exact mul_le_mul_of_nonneg_left hx hx0

/-- The normalized density has a finite Mellin integral with the same
explicit gamma and zeta bound. -/
theorem lintegral_idealKernelMajorant_le {A σ : ℝ} (hA : 0 < A) (hσ : 1 < σ) :
    (∫⁻ x in Ioi (0 : ℝ),
      (ENNReal.ofReal x * dirichletMajorantDensity (Module.finrank ℚ K) A
        (fun n => ENNReal.ofReal (idealCount K (n + 1) : ℝ)) x) *
          ENNReal.ofReal (x ^ (σ - 1))) ≤
      ENNReal.ofReal (A ^ σ * (riemannZeta (σ : ℂ)).re ^ Module.finrank ℚ K *
        Real.Gamma ((σ + 1) / 2) ^ Module.finrank ℚ K) := by
  let d := Module.finrank ℚ K
  let b (n : ℕ) := ENNReal.ofReal (idealCount K (n + 1) : ℝ)
  let B := dirichletMajorantDensity d A b
  have hd : 0 < d := Module.finrank_pos
  have hB : Measurable B := measurable_idealCountMajorantDensity K A
  have hpow : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ σ)) :=
    (Real.continuous_rpow_const (show 0 ≤ σ by linarith)).measurable.ennreal_ofReal
  calc
    _ = ∫⁻ x in Ioi (0 : ℝ), (B * fun y => ENNReal.ofReal (y ^ σ)) x := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
        with x hx
      have hx0 : 0 < x := hx
      change (ENNReal.ofReal x * B x) * ENNReal.ofReal (x ^ (σ - 1)) =
        B x * ENNReal.ofReal (x ^ σ)
      rw [← show σ - 1 + 1 = σ by ring, Real.rpow_add_one hx0.ne',
        ENNReal.ofReal_mul (Real.rpow_nonneg hx0.le _)]
      simp only [sub_add_cancel]
      ac_rfl
    _ ≤ ∫⁻ x, (B * fun y => ENNReal.ofReal (y ^ σ)) x :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = moment (dirichletMajorant d A b) σ := by
      rw [← lintegral_withDensity_eq_lintegral_mul volume hB hpow]
      change moment (volume.withDensity (dirichletMajorantDensity d A b)) σ = _
      rw [dirichletMajorant_eq_withDensity hd hA]
    _ ≤ _ := idealCount_majorant_moment_le K hA.le hσ

/-- The real weighted majorant is integrable and its integral is bounded by
the explicit product of the scale, Riemann zeta, and gamma factors. -/
theorem integral_idealKernelMajorant_le {A σ : ℝ} (hA : 0 < A) (hσ : 1 < σ) :
    IntegrableOn (fun x => idealKernelMajorant K A x * x ^ (σ - 1)) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), idealKernelMajorant K A x * x ^ (σ - 1)) ≤
        A ^ σ * (riemannZeta (σ : ℂ)).re ^ Module.finrank ℚ K *
          Real.Gamma ((σ + 1) / 2) ^ Module.finrank ℚ K := by
  let B := dirichletMajorantDensity (Module.finrank ℚ K) A
    (fun n => ENNReal.ofReal (idealCount K (n + 1) : ℝ))
  let q (x : ℝ) := (ENNReal.ofReal x * B x) * ENNReal.ofReal (x ^ (σ - 1))
  let t := A ^ σ * (riemannZeta (σ : ℂ)).re ^ Module.finrank ℚ K *
    Real.Gamma ((σ + 1) / 2) ^ Module.finrank ℚ K
  have hq : Measurable q := (measurable_id.ennreal_ofReal.mul
    (measurable_idealCountMajorantDensity K A)).mul
      ((Real.continuous_rpow_const (by linarith : 0 ≤ σ - 1)).measurable.ennreal_ofReal)
  have hle : (∫⁻ x in Ioi (0 : ℝ), q x) ≤ ENNReal.ofReal t :=
    lintegral_idealKernelMajorant_le K hA hσ
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have heq : (fun x => (q x).toReal) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x => idealKernelMajorant K A x * x ^ (σ - 1) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    simp only [q, idealKernelMajorant, B, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hx0, ENNReal.toReal_ofReal (Real.rpow_nonneg hx0 _)]
  have hDedekind : 0 ≤ (dedekindZeta K (σ : ℂ)).re := by
    rw [← tsum_norm_idealCount_eq_dedekindZeta K hσ]
    exact tsum_nonneg (fun _ => norm_nonneg _)
  have ht : 0 ≤ t := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hA.le _)
      (hDedekind.trans (SawinDedekindAux.dedekindZeta_re_le_riemannZeta_re_pow K hσ)))
    (pow_nonneg (Real.Gamma_pos_of_pos (by linarith)).le _)
  refine ⟨(integrable_toReal_of_lintegral_ne_top hq.aemeasurable hfin).congr heq, ?_⟩
  calc
    _ = ∫ x in Ioi (0 : ℝ), (q x).toReal := integral_congr_ae heq.symm
    _ = (∫⁻ x in Ioi (0 : ℝ), q x).toReal :=
      integral_toReal hq.aemeasurable (ae_lt_top hq hfin)
    _ ≤ t := by simpa only [ENNReal.toReal_ofReal ht] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle)

end SawinHeckeBoundAux

#print axioms SawinHeckeBoundAux.tsum_norm_groupedCoefficient_le_dedekindZeta
#print axioms SawinHeckeBoundAux.norm_groupedCoefficient_LSeries_le_riemannZeta_pow
#print axioms SawinHeckeBoundAux.idealCount_scaled_sum_eq
#print axioms SawinHeckeBoundAux.idealCount_majorant_moment_le
#print axioms SawinHeckeBoundAux.ae_norm_idealKernel_le
#print axioms SawinHeckeBoundAux.lintegral_idealKernelMajorant_le
#print axioms SawinHeckeBoundAux.integral_idealKernelMajorant_le
