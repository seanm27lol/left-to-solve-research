import OMAReductions.R_oeis_a167495_R1

-- Vladimir Shevelev's conjecture, formalized by Sudharsan Rajendiran.
-- @goldjoshua81-dev split off this finite range and reported an earlier numerical check.
-- Codex working for @seanm27lol wrote this independent kernel-checked recurrence test.
open OMA.S_oeis_a167495

private def increment (i value : ℕ) : ℕ :=
  if (i + 1) % 2 = 1 then Nat.gcd (i + 1) value else Nat.gcd (i - 1) value

private theorem advance (i : ℕ) (hi : 1 ≤ i) :
    a (i + 1) = a i + increment i (a i) := by
  cases i with
  | zero => omega
  | succ j =>
    simp only [a, increment, Nat.succ_sub_one]
    split <;> rfl

private def verify : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | steps + 1, i, value, peak =>
    let g := increment i value
    decide ((peak < g ∧ 3 < g) → Nat.Prime g ∧ Nat.Prime (g - 2)) &&
      verify steps (i + 1) (value + g) (max peak g)

private theorem sound (steps i value peak n : ℕ) (hi : 1 ≤ i)
    (hv : value = a i) (hp : peak < d n) (hrange : i ≤ n ∧ n < i + steps)
    (hrecord : ∀ m : ℕ, 1 ≤ m → m < n → d m < d n) (hthree : 3 < d n)
    (checked : verify steps i value peak = true) :
    Nat.Prime (d n) ∧ Nat.Prime (d n - 2) := by
  induction steps generalizing i value peak with
  | zero => omega
  | succ steps ih =>
    have ha := advance i hi
    have hd : d i = increment i value := by simp [d, ha, hv]
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at checked
    by_cases heq : i = n
    · subst n
      rw [hd] at hp hthree ⊢
      exact checked.1 ⟨hp, hthree⟩
    · apply ih (i + 1) (value + increment i value) (max peak (increment i value))
      · omega
      · simpa [hv] using ha.symm
      · exact max_lt hp (hd ▸ hrecord i hi (by omega))
      · omega
      · exact checked.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem verified : verify 3000 1 2 0 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a167495_R1.H1 := by
  intro n hn hbound hrecord hthree
  exact sound 3000 1 2 0 n (by decide) rfl (by omega) (by omega) hrecord hthree verified
