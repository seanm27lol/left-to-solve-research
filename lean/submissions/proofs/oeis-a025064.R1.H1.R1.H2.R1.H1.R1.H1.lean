import OMAReductions.R_oeis_a025064_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Data.Nat.Squarefree

/-!
Clark Kimberling supplied A025064 and Robert Israel the rank formula.
@DomTheDeveloper formalized the original statement. @josephabickel split
the parent by the number of prime factors. Codex working for @seanm27lol
identified the impossible singleton case and wrote this proof using Mathlib.
-/

theorem OMA.solution : OMA.R_oeis_a025064_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro p hp n hn hcomposite hsquarefree hsift hcard
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
  have hprime : q.Prime := Nat.prime_of_mem_primeFactors (n := n) (by simp [hq])
  have heq := Nat.prod_primeFactors_of_squarefree hsquarefree
  rw [hq, Finset.prod_singleton] at heq
  exact (hcomposite (heq ▸ hprime)).elim
