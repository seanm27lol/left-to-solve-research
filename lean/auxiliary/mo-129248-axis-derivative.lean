import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

open Filter MeasureTheory
open scoped Topology

namespace Evidence129

private theorem deriv_oscillatory {m : ℕ} {f k : EuclideanSpace ℝ (Fin m) → ℝ}
    {φ ψ : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (hk : Continuous k) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hd : ∀ z, HasDerivAt φ (ψ z) z) (hb : ∀ z, |ψ z| ≤ 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, f x * φ (s * k x))
      (∫ x, (f x * k x) * ψ (t * k x)) t := by
  let F := fun s : ℝ => fun x => f x * φ (s * k x)
  let D := fun s : ℝ => fun x => (f x * k x) * ψ (s * k x)
  have hF (s : ℝ) : Continuous (F s) :=
    hf.mul (hφ.comp (continuous_const.mul hk))
  have hD (s : ℝ) : Continuous (D s) :=
    (hf.mul hk).mul (hψ.comp (continuous_const.mul hk))
  have hfk : HasCompactSupport (fun x => f x * k x) := hs.mul_right
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (x₀ := t)
    (bound := fun x => |f x * k x|) (s := Set.univ) (by simp)
    (.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).integrable_of_hasCompactSupport hs.mul_right)
    (hD t).aestronglyMeasurable ?_
    ((hf.mul hk).abs.integrable_of_hasCompactSupport hfk.abs) ?_).2
  · apply Filter.Eventually.of_forall
    intro x s _
    simpa [D, Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_left (hb (s * k x)) (abs_nonneg (f x * k x))
  · apply Filter.Eventually.of_forall
    intro x s _
    have h := (hd (s * k x)).comp s ((hasDerivAt_id s).mul_const (k x))
    simpa [F, D, mul_assoc, mul_comm, mul_left_comm] using h.const_mul (f x)

theorem deriv_two_axis_cosine {m : ℕ} {f k : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) (hk : Continuous k) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => ∫ x, f x * Real.cos (s * k x)) t =
      -(∫ x, (k x)^2 * f x * Real.cos (t * k x)) := by
  have h₁ : deriv (fun s : ℝ => ∫ x, f x * Real.cos (s * k x)) =
      fun s => ∫ x, (f x * k x) * (-Real.sin (s * k x)) := by
    funext s
    exact (deriv_oscillatory hf hs hk Real.continuous_cos Real.continuous_sin.neg
      Real.hasDerivAt_cos (fun z => by simpa using Real.abs_sin_le_one z) s).deriv
  have hs' : HasCompactSupport (fun x => f x * k x) := hs.mul_right
  have h₂ := (deriv_oscillatory (hf.mul hk) hs' hk Real.continuous_sin.neg
    Real.continuous_cos.neg (fun z => (Real.hasDerivAt_sin z).neg)
    (fun z => by simpa using Real.abs_cos_le_one z) t).deriv
  simp only [Pi.mul_apply, Pi.neg_apply] at h₂
  rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, h₁, h₂, ← integral_neg]
  congr 1
  funext x
  ring

#print axioms deriv_two_axis_cosine
end Evidence129
