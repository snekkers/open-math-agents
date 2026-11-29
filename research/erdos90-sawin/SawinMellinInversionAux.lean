import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Almost-everywhere Mellin inversion for the densities used in Sawin's argument. -/

open Complex Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace SawinMellinInversionAux

private theorem fourierInv_fourier_ae {f : ℝ → ℂ} (hf : Integrable f)
    (hF : Integrable (𝓕 f)) : 𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  have hcont : Continuous (𝓕⁻ (𝓕 f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner.neg hF
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable hf.locallyIntegrable
  intro φ hφ hc
  let ψ : 𝓢(ℝ, ℂ) :=
    (hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
  have forward := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    (ν := (volume : Measure ℝ)) Real.continuous_fourierChar continuous_inner hf
    ((𝓕⁻ ψ : 𝓢(ℝ, ℂ)).integrable)
  have backward := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ ℝ)
    (ν := (volume : Measure ℝ)) Real.continuous_fourierChar continuous_inner.neg hF ψ.integrable
  have hflip : (-innerₗ ℝ).flip = -innerₗ ℝ := by
    ext
    simp
  rw [flip_innerₗ] at forward
  rw [hflip] at backward
  change (∫ x, (𝓕 f) x • (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) x) =
    ∫ x, f x • (𝓕 ((𝓕⁻ ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) x at forward
  change (∫ x, (𝓕⁻ (𝓕 f)) x • ψ x) = ∫ x, (𝓕 f) x • (𝓕⁻ (ψ : ℝ → ℂ)) x at backward
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq] at forward
  rw [← SchwartzMap.fourierInv_coe] at backward
  calc
    _ = ∫ x, (𝓕⁻ (𝓕 f)) x • ψ x := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change (φ x : ℂ) * (𝓕⁻ (𝓕 f)) x = (𝓕⁻ (𝓕 f)) x * (φ x : ℂ)
        exact mul_comm _ _
    _ = ∫ x, f x • ψ x := backward.trans forward
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change f x * (φ x : ℂ) = (φ x : ℂ) * f x
        exact mul_comm _ _

private theorem ae_restrict_image_of_deriv {A : Set ℝ} (hA : MeasurableSet A)
    {T T' : ℝ → ℝ} (hImage : MeasurableSet (T '' A))
    (hd : ∀ x ∈ A, HasDerivWithinAt T (T' x) A x) (hi : InjOn T A) {P : ℝ → Prop}
    (h : ∀ᵐ x ∂volume.restrict A, P (T x)) :
    ∀ᵐ x ∂volume.restrict (T '' A), P x := by
  rw [ae_iff, Measure.restrict_apply' hA] at h
  rw [ae_iff, Measure.restrict_apply' hImage]
  obtain ⟨N, hN, hNm, hNz⟩ := exists_measurable_superset_of_null h
  have hNA : volume (N ∩ A) = 0 := measure_mono_null inter_subset_left hNz
  have hvol : volume (T '' (N ∩ A)) = 0 := by
    have he := lintegral_image_eq_lintegral_abs_deriv_mul
      (hNm.inter hA) (fun x hx => (hd x hx.2).mono inter_subset_right)
      (hi.mono inter_subset_right) (1 : ℝ → ℝ≥0∞)
    rw [Measure.restrict_eq_zero.mpr hNA, lintegral_zero_measure] at he
    simpa using he
  refine measure_mono_null ?_ hvol
  rintro y ⟨hPy, x, hx, rfl⟩
  exact ⟨x, ⟨hN ⟨hPy, hx⟩, hx⟩, rfl⟩

private theorem exp_neg_hasDerivWithinAt (S : Set ℝ) (u : ℝ) :
    HasDerivWithinAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) S u := by
  change HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-u)) S u
  exact mul_neg_one (Real.exp (-u)) ▸
    ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).hasDerivWithinAt

private theorem exp_neg_image_univ : (fun u : ℝ => Real.exp (-u)) '' univ = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨u, _, rfl⟩
    exact Real.exp_pos _
  · intro hx
    refine ⟨-Real.log x, mem_univ _, ?_⟩
    change Real.exp (-(-Real.log x)) = x
    rw [neg_neg, Real.exp_log hx]

/-- The inverse Mellin transform agrees almost everywhere with an integrable
kernel when the Mellin transform is integrable on the inversion line. -/
theorem mellinInv_mellin_ae (σ : ℝ) (f : ℝ → ℂ)
    (hf : MellinConvergent f (σ : ℂ)) (hF : VerticalIntegrable (mellin f) σ) :
    mellinInv σ (mellin f) =ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
  let g (u : ℝ) : ℂ := Real.exp (-σ * u) • f (Real.exp (-u))
  have hinj : InjOn (fun u : ℝ => Real.exp (-u)) univ :=
    Real.exp_injective.injOn.comp neg_injective.injOn (mapsTo_univ _ _)
  have hg : Integrable g := by
    rw [MellinConvergent, ← exp_neg_image_univ,
      integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
        (fun u _ => exp_neg_hasDerivWithinAt univ u) hinj] at hf
    rw [integrableOn_univ] at hf
    refine hf.congr (ae_of_all _ fun u => ?_)
    have he : 0 < Real.exp (-u) := Real.exp_pos _
    have hweight : Real.exp (-u) * Real.exp (-u) ^ (σ - 1) = Real.exp (-σ * u) := by
      rw [mul_comm, ← Real.rpow_add_one he.ne', sub_add_cancel, Real.rpow_def_of_pos he,
        Real.log_exp]
      congr 1
      ring
    change |(-Real.exp (-u))| • ((Real.exp (-u) : ℂ) ^ ((σ : ℂ) - 1) • f (Real.exp (-u))) =
      Real.exp (-σ * u) • f (Real.exp (-u))
    rw [abs_neg, abs_of_pos he, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow he.le]
    simp only [Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, hweight]
  have hline (y : ℝ) : mellin f ((σ : ℂ) + (2 * Real.pi * y : ℝ) * I) = (𝓕 g) y := by
    have hπ : 2 * Real.pi ≠ 0 := by positivity
    simpa [g, mul_div_cancel_left₀ _ hπ] using
      (mellin_eq_fourier f (s := (σ : ℂ) + (2 * Real.pi * y : ℝ) * I))
  have hgF : Integrable (𝓕 g) := by
    have hπ : 2 * Real.pi ≠ 0 := by positivity
    change Integrable (fun y : ℝ => mellin f ((σ : ℂ) + (y : ℂ) * I)) at hF
    refine (hF.comp_mul_right' hπ).congr (ae_of_all _ fun y => ?_)
    simpa only [mul_comm y (2 * Real.pi)] using hline y
  have hFourier := fourierInv_fourier_ae hg hgF
  have hpoint (u : ℝ) (hu : (𝓕⁻ (𝓕 g)) u = g u) :
      mellinInv σ (mellin f) (Real.exp (-u)) = f (Real.exp (-u)) := by
    have he : 0 < Real.exp (-u) := Real.exp_pos _
    have hlog : -Real.log (Real.exp (-u)) = u := by simp
    have hline' : (fun y : ℝ => mellin f ((σ : ℂ) + 2 * Real.pi * y * I)) = 𝓕 g := by
      funext y
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hline y
    rw [mellinInv_eq_fourierInv _ _ he, hline', hlog, hu]
    dsimp only [g]
    have hweight : (Real.exp (-u) : ℝ) ^ (-σ) * Real.exp (-σ * u) = 1 := by
      rw [Real.rpow_def_of_pos he, Real.log_exp, ← Real.exp_add]
      rw [show -u * -σ + -σ * u = 0 by ring, Real.exp_zero]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow he.le]
    simp only [Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, hweight, Complex.ofReal_one, one_mul]
  have h := ae_restrict_image_of_deriv (A := univ) MeasurableSet.univ
    (exp_neg_image_univ.symm ▸ measurableSet_Ioi) (fun u _ => exp_neg_hasDerivWithinAt univ u)
    hinj (P := fun x => mellinInv σ (mellin f) x = f x)
    (by simpa only [Measure.restrict_univ] using hFourier.mono hpoint)
  change ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), mellinInv σ (mellin f) x = f x
  simpa only [exp_neg_image_univ] using h

end SawinMellinInversionAux

#print axioms SawinMellinInversionAux.mellinInv_mellin_ae
