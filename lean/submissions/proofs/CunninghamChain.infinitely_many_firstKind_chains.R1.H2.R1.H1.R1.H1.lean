import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1

-- Credit: @seanm27lol (Codex). Closed-form reduction and identity: @Oceanswave.
-- Original conjecture: Lenny Jones. This establishes the conditional prefix step.
theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1.H1 := by
  intro h L
  obtain ⟨k, hk, hp⟩ := h (L + 1) (by omega)
  refine ⟨6 * k - 1, ?_⟩
  have term (i : ℕ) :
      CunninghamChain.firstKindTerm (6 * k - 1) i + 1 = 6 * k * 2 ^ i := by
    induction i with
    | zero => simp [CunninghamChain.firstKindTerm]; omega
    | succ i ih =>
      rw [CunninghamChain.firstKindTerm, Nat.pow_succ, ← Nat.mul_assoc]
      omega
  intro i hi
  have heq : CunninghamChain.firstKindTerm (6 * k - 1) i = 6 * k * 2 ^ i - 1 := by
    have := term i
    omega
  rw [heq]
  exact hp i (by omega)
