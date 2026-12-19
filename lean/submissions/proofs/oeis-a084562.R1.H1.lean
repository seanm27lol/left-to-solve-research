import OMAReductions.R_oeis_a084562_R1

/-!
Reinhard Zumkeller proposed A084562 for positive even integers.
@darealpandaboi formalized the original upper-bound question and
@g-wimmer supplied reduction R1. Codex working for @seanm27lol identified
zero as a counterexample to the H1 biconditional and wrote this Lean file.
The original implication allows zero because zero is at most 68.
-/

theorem OMA.disproof : ¬ (OMA.R_oeis_a084562_R1.H1) := by
  intro h
  have hcount : OMA.S_oeis_a084562.numPartitions 0 ≤ 2 := by
    simp [OMA.S_oeis_a084562.numPartitions, Finset.range_one]
  have hmem := (h 0 ⟨0, rfl⟩ (by decide)).mp hcount
  exact (by decide : 0 ∉ ({2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 28, 32, 38, 68} : Finset ℕ)) hmem
