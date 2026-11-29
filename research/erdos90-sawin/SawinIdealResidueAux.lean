import SawinIdealContourAux

/-! A bound at one from the reflected ideal kernel. -/

open Complex Filter MeasureTheory NumberField Set
open SawinCMNormalizationAux SawinHeckeAux SawinHeckeBoundAux SawinIdealMellinAux
open scoped NumberField Topology

namespace SawinIdealResidueAux

variable (F K : Type*) [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

/-- An entire symmetric continuation with controlled strip growth satisfies
the pointwise estimate of the Hecke argument, before optimization in `σ`. -/
theorem norm_relative_completion_one_le (H : ℂ → ℂ) (hH : Differentiable ℂ H)
    (hSym : ∀ z, H (1 - z) = H z)
    (hRight : ∀ z : ℂ, 1 < z.re → H z = relativeCompletedSeries F K z)
    {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hGrowth : ∀ z : ℂ, z.re ∈ Ioo (-2 : ℝ) 3 →
      ‖H z‖ ≤ D * Real.exp (B * (1 + |z.im|) ^ 2))
    {σ : ℝ} (hσ : 1 < σ) :
    ‖H 1‖ ≤ 2 * (relativeScale F K ^ σ *
      (riemannZeta (σ : ℂ)).re ^ Module.finrank ℚ F *
      Real.Gamma ((σ + 1) / 2) ^ Module.finrank ℚ F) := by
  let A := relativeScale F K
  let χ : Ideal (𝓞 F) → ℂ := SawinQuadraticEulerAux.quadraticIdealWeight F K
  let S := mellinInv 3 H
  let g (x : ℝ) := idealKernelMajorant F A x * x ^ (σ - 1)
  have hA : 0 < A := relativeScale_pos F K
  have hχ (I : Ideal (𝓞 F)) : ‖χ I‖ ≤ 1 :=
    SawinQuadraticEulerAux.norm_quadraticIdealWeight_le F K I
  obtain ⟨hEq, hRec⟩ :=
    SawinIdealContourAux.relative_mellinInv_reciprocal F K H hH hSym hRight hD hB hGrowth
  obtain ⟨hg, hbound⟩ := integral_idealKernelMajorant_le F hA hσ
  have hSubset : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
  have hg0 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ g x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
      with x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    exact mul_nonneg (mul_nonneg hx0 ENNReal.toReal_nonneg) (Real.rpow_nonneg hx0 _)
  have hmono := setIntegral_mono_set hg hg0 (Filter.Eventually.of_forall hSubset)
  have hNorm : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)), ‖S x‖ ≤ idealKernelMajorant F A x := by
    apply ae_restrict_of_ae_restrict_of_subset hSubset
    filter_upwards [hEq, ae_norm_idealKernel_le F χ hχ hA] with x hx hmajor
    simpa only [S, hx, idealKernel] using hmajor
  have hPoint (s : ℝ) (hs : 1 < s) (hsσ : s ≤ σ) :
      ‖H (s : ℂ)‖ ≤ 2 * ∫ x in Ioi (0 : ℝ), g x := by
    have hsr : 1 < (s : ℂ).re := by simpa
    obtain ⟨hconv, hvalue⟩ := relativeCompletedSeries_hasMellin K F hsr
    have hwEq : (fun x : ℝ => (x : ℂ) ^ ((s : ℂ) - 1) * S x) =ᵐ[volume.restrict (Ioi 0)]
        fun x => (x : ℂ) ^ ((s : ℂ) - 1) * idealKernel F χ A x :=
      hEq.mono (fun x hx => congrArg ((x : ℂ) ^ ((s : ℂ) - 1) * ·) hx)
    have hSM : MellinConvergent S (s : ℂ) := by
      unfold MellinConvergent at hconv ⊢
      exact Integrable.congr hconv hwEq.symm
    have hM : H (s : ℂ) = mellin S (s : ℂ) := by
      rw [hRight _ hsr, ← hvalue]
      exact (integral_congr_ae hwEq).symm
    have hsplit := mellin_eq_split_of_reciprocal S S 1 (s : ℂ) hSM
      (fun x hx => by simpa using hRec x (zero_lt_one.trans hx))
    rw [hM, hsplit, one_mul]
    have hTail {e : ℂ} (he : e.re ≤ σ - 1) :
        ‖∫ x in Ioi (1 : ℝ), (x : ℂ) ^ e * S x‖ ≤ ∫ x in Ioi (0 : ℝ), g x := by
      refine (norm_integral_le_of_norm_le (hg.mono_set hSubset) ?_).trans hmono
      filter_upwards [hNorm, ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))]
        with x hxNorm hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
      calc
        _ ≤ x ^ (σ - 1) * idealKernelMajorant F A x :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx.le he) hxNorm
            (norm_nonneg _) (Real.rpow_nonneg hx0.le _)
        _ = g x := mul_comm _ _
    have hUpper : ((s : ℂ) - 1).re ≤ σ - 1 := by simp only [sub_re, ofReal_re, one_re]; linarith
    have hLower : (-(s : ℂ)).re ≤ σ - 1 := by simp only [neg_re, ofReal_re]; linarith
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hTail hUpper) (hTail hLower))
  have hc : Continuous (fun s : ℝ => ‖H (s : ℂ)‖) :=
    (hH.continuous.comp Complex.continuous_ofReal).norm
  have hlim : Tendsto (fun s : ℝ => ‖H (s : ℂ)‖) (𝓝[>] (1 : ℝ))
      (𝓝 ‖H ((1 : ℝ) : ℂ)‖) := hc.continuousAt.continuousWithinAt
  have hClose : ‖H 1‖ ≤ 2 * ∫ x in Ioi (0 : ℝ), g x := by
    rw [← Complex.ofReal_one]
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hσ).filter_mono nhdsWithin_le_nhds]
      with s hs hsσ
    exact hPoint s hs hsσ.le
  exact hClose.trans (mul_le_mul_of_nonneg_left hbound (by norm_num))

/-- Pointwise bound for the ratio of Dedekind residues, with the
normalization at one cancelled. -/
theorem relative_residue_ratio_le [Algebra.IsQuadraticExtension F K] (H : ℂ → ℂ) (hH : Differentiable ℂ H)
    (hSym : ∀ z, H (1 - z) = H z)
    (hRight : ∀ z : ℂ, 1 < z.re → H z = relativeCompletedSeries F K z)
    {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hGrowth : ∀ z : ℂ, z.re ∈ Ioo (-2 : ℝ) 3 →
      ‖H z‖ ≤ D * Real.exp (B * (1 + |z.im|) ^ 2))
    {σ : ℝ} (hσ : 1 < σ) :
    dedekindZeta_residue K / dedekindZeta_residue F ≤
      2 * (relativeScale F K ^ (σ - 1) *
        (riemannZeta (σ : ℂ)).re ^ Module.finrank ℚ F *
        Real.Gamma ((σ + 1) / 2) ^ Module.finrank ℚ F) := by
  let A := relativeScale F K
  let R := dedekindZeta_residue K / dedekindZeta_residue F
  have hA : 0 < A := relativeScale_pos F K
  have hR : 0 < R := div_pos (dedekindZeta_residue_pos K) (dedekindZeta_residue_pos F)
  have hc : Continuous (fun s : ℝ => H (s : ℂ)) := hH.continuous.comp Complex.continuous_ofReal
  have hlim : Tendsto (fun s : ℝ => H (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (H ((1 : ℝ) : ℂ))) :=
    hc.continuousAt.continuousWithinAt
  have hlim' : Tendsto (fun s : ℝ => H (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 ((A * R : ℝ) : ℂ)) := by
    have ht := tendsto_relativeCompletedSeries_one F K
    rw [← Complex.ofReal_div, ← Complex.ofReal_mul] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hRight _ (by simpa using (mem_Ioi.mp hs : 1 < s))).symm
  have hnorm : ‖H 1‖ = A * R := by
    rw [← Complex.ofReal_one, tendsto_nhds_unique hlim hlim', Complex.norm_real,
      Real.norm_of_nonneg (mul_pos hA hR).le]
  have h := norm_relative_completion_one_le F K H hH hSym hRight hD hB hGrowth hσ
  rw [hnorm] at h
  change R ≤ 2 * (A ^ (σ - 1) * _ * _)
  rw [Real.rpow_sub_one hA.ne']
  have h' : R ≤ (2 * (A ^ σ * (riemannZeta (σ : ℂ)).re ^ Module.finrank ℚ F *
      Real.Gamma ((σ + 1) / 2) ^ Module.finrank ℚ F)) / A :=
    (le_div_iff₀ hA).mpr (by simpa only [mul_comm R A] using h)
  convert h' using 1
  ring

end SawinIdealResidueAux

#print axioms SawinIdealResidueAux.norm_relative_completion_one_le
#print axioms SawinIdealResidueAux.relative_residue_ratio_le
