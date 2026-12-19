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

-- Each row packs up to three pairs. A pair (x,y) uses the code 23*x+y;
-- its nine bits suffice throughout the bounded box. Unused slots may be zero.
private def rows : Array ℕ := #[
  0, 23, 12288, 23553, 35375, 35865, 2, 47152, 47687, 0, 26, 30194691, 59441, 72, 0,
  117, 95, 27, 70660, 71218, 60489, 0, 140, 96, 0, 0, 28, 37023237, 51, 82506,
  162, 0, 97, 163, 142, 0, 120, 29, 83974, 52, 75, 0, 0, 73314, 0,
  165, 0, 94329, 185, 0, 30, 95239, 53, 76, 85136, 0, 95843, 0, 0, 0,
  122, 0, 0, 188, 0, 85535, 8, 74294, 77, 0, 0, 100, 189, 0, 0,
  123, 207, 208, 168, 0, 209, 0, 74784, 97289, 55, 107598, 0, 0, 101, 0,
  0, 0, 108156, 169, 0, 0, 191, 0, 0, 147, 0, 108577, 10, 56, 79,
  0, 0, 102, 0, 0, 170, 98429, 213, 0, 0, 0, 0, 0, 148, 0,
  0, 0, 34, 117771, 118329, 109648, 0, 232, 98919, 171, 0, 0, 119422, 0, 0,
  0, 0, 0, 0, 119957, 215, 0, 0, 0, 0, 35, 12, 99386, 120401, 0,
  172, 104, 0, 0, 0, 127, 0, 216, 0, 236, 0, 0, 150, 0, 0,
  0, 0, 0, 195, 0, 36, 13, 121403, 88658, 0, 0, 111209, 0, 0, 0,
  128, 0, 0, 0, 0, 0, 0, 122007, 0, 0, 0, 196, 0, 0, 0,
  0, 0, 111653, 89102, 129596, 130131, 0, 0, 130666, 239, 0, 0, 129, 256, 0,
  0, 0, 0, 0, 152, 257, 197, 0, 0, 0, 219, 0, 0, 240, 258,
  175, 38, 15, 61, 84, 0, 0, 107, 0, 0, 259, 130, 0, 0, 0,
  0, 0, 0, 101529, 241, 220, 0, 0, 260, 0, 0, 0, 0, 0, 176,
  0, 0, 39, 16, 62, 85, 0, 0, 133740, 0, 0, 0, 124035, 0, 0,
  0, 0, 113351, 0, 154, 0, 0, 0, 0, 0, 262, 0, 0, 0, 0,
  177, 0, 0, 0, 0, 40, 17, 124479, 86, 0, 0, 109, 0, 0, 263,
  132, 222, 0, 200, 0, 0, 0, 155, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 178, 244, 264, 0, 276, 277, 0, 41, 142354, 64, 87, 0,
  0, 142958, 223, 0, 0, 133, 201, 0, 280, 0, 0, 0, 156, 265, 0,
  0, 0, 281, 245, 0, 0, 0, 0, 179, 0, 0, 0, 0, 282, 0,
  0, 0, 42, 19, 65, 114776, 0, 0, 136303, 0, 0, 145098, 134, 0, 0,
  0, 0, 0, 0, 126109, 0, 0, 0, 0, 0, 0, 284, 0, 0, 0,
  180, 0, 0, 0, 0, 267, 0, 0, 0, 0, 225, 43, 20, 145986, 89,
  0, 0, 112, 203, 0, 0, 135, 247, 0, 0, 0, 0, 0, 158, 0,
  0, 0, 286, 0, 268, 0, 0, 0, 0, 181, 0, 0, 0, 0, 0,
  0, 0, 226, 0, 0, 0, 0, 44, 146965, 67, 90, 0, 127180, 113, 0,
  0, 0, 136, 0, 0, 269, 0, 0, 0, 159, 0, 0, 0, 0, 0,
  0, 288, 0, 0, 0, 182, 0, 0, 0, 0, 0, 227, 0, 0, 0,
  0, 0, 0, 0, 249, 45, 22, 68, 70883931, 0, 0, 148082, 0, 0, 0,
  137, 0, 0, 0, 0, 0]

private def unpack (u : ℕ) : ℕ × ℕ := (u / 23, u % 23)

private def candidates (k : ℕ) : List (ℕ × ℕ) :=
  let b := rows[k]?.getD 0
  [unpack (b % 512), unpack (b / 512 % 512), unpack (b / (512 * 512))]

-- Only the 299 input pairs need verification. Each Lucas index is checked
-- separately so that the kernel can discard the previous computation.
private def CoversIndex (x : ℕ) : Prop :=
  ∀ y : Fin 23, lucas x + y.val ^ 2 ≤ 500 →
    (x, y.val) ∈ candidates (lucas x + y.val ^ 2)

set_option maxRecDepth 12000 in
private theorem covered (x : ℕ) (hx : x < 13) : CoversIndex x := by
  interval_cases x <;> unfold CoversIndex <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a362528_R1.H1 := by
  intro k hk
  have sub : {p : ℕ × ℕ | lucas p.1 + p.2 ^ 2 = k} ⊆ ((candidates k).toFinset : Set (ℕ × ℕ)) := by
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
    have hm := covered x hx ⟨y, hy⟩ (by simpa [h] using hk)
    simpa [h] using hm
  calc
    _ ≤ ((candidates k).toFinset : Set (ℕ × ℕ)).ncard := Set.ncard_le_ncard sub (candidates k).toFinset.finite_toSet
    _ = (candidates k).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (candidates k).length := List.toFinset_card_le _
    _ = 3 := rfl
