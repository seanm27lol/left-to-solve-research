import OMAReductions.R_oeis_a362528_R1

/- Robert Israel posed the Lucas-plus-square question. @mradon1337 supplied its
Lean statement and the finite-box observation in R1, merged in @SebasBlackburn's
batch. @vick33 previously checked a much larger range via divisor pairs.
Codex working for @seanm27lol implemented this independent finite-box proof. -/
open OMA.S_oeis_a362528

private theorem lucas_from_thirteen (n : ℕ) : 500 < lucas (13 + n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : 13 + (n + 1) = (12 + n) + 2 := by omega
    rw [e, lucas]
    have e' : 12 + n + 1 = 13 + n := by omega
    rw [e']
    omega

private def boxFiber (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range 13).product (Finset.range 23)).filter
    (fun p => lucas p.1 + p.2 ^ 2 = k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem counts : ∀ k : Fin 501, (boxFiber k.val).card ≤ 3 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a362528_R1.H1 := by
  intro k hk
  have sub : {p : ℕ × ℕ | lucas p.1 + p.2 ^ 2 = k} ⊆ (boxFiber k : Set (ℕ × ℕ)) := by
    rintro ⟨x,y⟩ h
    change lucas x + y ^ 2 = k at h
    have hx : x < 13 := by
      by_contra! hlarge
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlarge
      have := lucas_from_thirteen d
      omega
    have hy : y < 23 := by
      by_contra! hlarge
      nlinarith [Nat.mul_self_le_mul_self hlarge]
    simpa [boxFiber, hx, hy] using h
  calc
    _ ≤ (boxFiber k : Set (ℕ × ℕ)).ncard := Set.ncard_le_ncard sub (boxFiber k).finite_toSet
    _ = (boxFiber k).card := Set.ncard_coe_finset _
    _ ≤ 3 := counts ⟨k, by omega⟩
