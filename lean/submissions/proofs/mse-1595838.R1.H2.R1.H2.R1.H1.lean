import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1

/-!
Chad Shin posed the Fibonacci totient question. @Oceanswave supplied the
additive-offset reduction. Codex working for @seanm27lol supplied this Lean
proof of its first implication.
-/

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1_H2_R1.H1 := by
  intro h n m hn hlt hle hnd
  have hne : m ≠ 2 * n := by
    intro hm
    exact hnd ⟨2, by omega⟩
  have hoff := h n (m - n) hn (by omega) (by omega)
  rwa [show n + (m - n) = m by omega] at hoff
