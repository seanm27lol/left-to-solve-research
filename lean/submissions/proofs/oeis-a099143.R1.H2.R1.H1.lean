import OMAReductions.R_oeis_a099143_R1_H2_R1

/-!
Credit: @seanm27lol (Codex working for Sean).
T. D. Noe authored OEIS A099143. @trnorga formalized its shift-six conjecture.
This proof combines @loopstudioapp's factorial cancellation lemma with
@josephabickel's formula for the Kempner function of a squarefree integer.
It proves the named mixed-squarefreeness step H1.
-/

open OMA.S_oeis_a099143 OMA.R_oeis_a099143_R1 OMA.R_oeis_a099143_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a099143_R1_H2_R1.H1 := by
  intro k hk _ _ _ _ hsq heq
  have hn : 1 < k + 6 := by omega
  have hne : (k + 6).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  let p := (k + 6).primeFactors.max' hne
  have hmem : p ∈ (k + 6).primeFactors := Finset.max'_mem _ hne
  obtain ⟨hp, hright, _⟩ := Nat.mem_primeFactors.mp hmem
  have hvalue : kempner (k + 6) = p := kempner_of_squarefree hn hsq
  have hleft : p ∣ k := by
    by_contra h
    exact dvd_of_kempner_eq hk hp (heq.trans hvalue) (hp.coprime_iff_not_dvd.mpr h).symm
  have hsix : p ∣ 6 := (Nat.dvd_add_right hleft).mp hright
  have hle : p ≤ 3 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 6) hsix
    have htwo := hp.two_le
    by_contra! h
    have : p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases this with h4 | h5 | h6
    · rw [h4] at hp
      exact (by decide : ¬ Nat.Prime 4) hp
    · rw [h5] at hsix
      exact (by decide : ¬ 5 ∣ (6 : ℕ)) hsix
    · rw [h6] at hp
      exact (by decide : ¬ Nat.Prime 6) hp
  have hd := (kempner_spec (show 1 ≤ k + 6 by omega)).2
  rw [hvalue] at hd
  have hsmall : k + 6 ∣ 6 :=
    dvd_trans hd (Nat.factorial_dvd_factorial hle : p.factorial ∣ Nat.factorial 3)
  have := Nat.le_of_dvd (by decide : 0 < 6) hsmall
  omega
