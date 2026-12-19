import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

open MeasureTheory
namespace Evidence129

theorem complex_axis_eq_cosine {m : ℕ} {f k : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) (hk : Continuous k)
    (he : ∀ x, f (-x) = f x) (ho : ∀ x, k (-x) = -k x) (s : ℝ) :
    (∫ x, (f x : ℂ) * Complex.exp ((-(s * k x) : ℝ) * Complex.I)) =
      (↑(∫ x, f x * Real.cos (s * k x)) : ℂ) := by
  let F := fun x => (f x : ℂ) * Complex.exp ((-(s * k x) : ℝ) * Complex.I)
  have c : Continuous F := by dsimp [F]; fun_prop
  have hf' : HasCompactSupport (fun x => (f x : ℂ)) := hs.comp_left Complex.ofReal_zero
  have iF : Integrable F := c.integrable_of_hasCompactSupport hf'.mul_right
  have reF (x) : (F x).re = f x * Real.cos (s * k x) := by
    simp [F, Complex.mul_re, Complex.exp_re, Complex.mul_im]
  have imF (x) : (F x).im = -(f x * Real.sin (s * k x)) := by
    simp [F, Complex.mul_im, Complex.exp_im, Complex.mul_re]
  apply Complex.ext
  · change RCLike.re (∫ x, F x) = _
    rw [← integral_re iF, Complex.ofReal_re]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall reF
  · change RCLike.im (∫ x, F x) = _
    rw [← integral_im iF, Complex.ofReal_im]
    have odd' (x) : (F (-x)).im = -(F x).im := by simp [imF, he, ho]
    let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := LinearIsometryEquiv.neg ℝ
    have hz : (∫ x, (F (-x)).im) = ∫ x, (F x).im :=
      e.measurePreserving.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun x => (F x).im)
    simp_rw [odd'] at hz
    rw [integral_neg] at hz
    change (∫ x, (F x).im) = 0
    linarith

#print axioms complex_axis_eq_cosine
end Evidence129
