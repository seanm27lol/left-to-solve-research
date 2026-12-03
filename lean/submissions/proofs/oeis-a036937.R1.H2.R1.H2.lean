import OMAReductions.R_oeis_a036937_R1_H2_R1

-- Patrick De Geest's A036937 asks about primes with only digits 2 and 3.
-- @niclorusso formalized the statement; @gaudinfrederic split off the tail.
-- @perturbedmuffin proposed this
-- upper bound and the cube-suffix argument. Codex working for Sean wrote
-- the Lean proof. This step counts proper prime powers only.
namespace RestrictedPrimePowers

private def words : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | d + 1 => (words d).image (List.cons 2) ∪ (words d).image (List.cons 3)

private theorem words_card (d : ℕ) : (words d).card ≤ 2 ^ d := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    unfold words
    calc
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (words d).card + (words d).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ _ := by rw [pow_succ]; omega

private theorem mem_words (l : List ℕ) (h : ∀ x ∈ l, x = 2 ∨ x = 3) :
    l ∈ words l.length := by
  induction l with
  | nil => simp [words]
  | cons a l ih =>
    have hl := ih (fun x hx => h x (by simp [hx]))
    rcases h a (by simp) with rfl | rfl <;> simp [words, hl]

private theorem last_digit {m : ℕ} (hm : 0 < m)
    (h : ∀ x ∈ Nat.digits 10 m, x = 2 ∨ x = 3) : m % 10 = 2 ∨ m % 10 = 3 := by
  apply h
  rw [Nat.digits_def' (by decide) hm]
  simp

private theorem square_excluded (x : ℕ) :
    ¬ ((x^2) % 10 = 2 ∨ (x^2) % 10 = 3) := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 10)
  interval_cases x % 10 <;> decide

private theorem cube_ends_seven {p : ℕ} (hp : p.Prime)
    (h : (p^3) % 10 = 2 ∨ (p^3) % 10 = 3) : p % 10 = 7 := by
  rw [Nat.pow_mod] at h
  have ho : p = 2 ∨ p % 2 = 1 := hp.eq_two_or_odd
  have bound := Nat.mod_lt p (by decide : 0 < 10)
  interval_cases hlast : p % 10 <;> first | rfl | (norm_num [hlast] at h <;> omega)

private theorem cube_ordered {u v d : ℕ} (hu : u % 10 = 7) (hv : v % 10 = 7)
    (h : u ^ 3 ≡ v ^ 3 [MOD 10 ^ d]) (horder : u ≤ v) (hlt : v < 10 ^ d) : u = v := by
  let F := u*u + u*v + v*v
  have hf : F % 10 = 7 := by
    have a : u ≡ 7 [MOD 10] := hu
    have b : v ≡ 7 [MOD 10] := hv
    exact ((a.mul a).add (a.mul b)).add (b.mul b)
  have hc : Nat.Coprime 10 F := by
    change Nat.gcd 10 F = 1
    rw [Nat.gcd_rec, hf]
    decide
  have hd : 10 ^ d ∣ v^3 - u^3 := (Nat.modEq_iff_dvd' (by gcongr)).mp h
  have heq : v^3 - u^3 = (v-u)*F := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le horder
    subst v
    dsimp [F]
    rw [show (u+t)^3 = u^3 + t*(u*u+u*(u+t)+(u+t)*(u+t)) by ring]
    simp
  rw [heq] at hd
  have hd' : 10 ^ d ∣ v-u := (hc.pow_left d).dvd_of_dvd_mul_right hd
  by_contra hn
  have := Nat.le_of_dvd (by omega : 0 < v-u) hd'
  omega

private theorem cube_eq {u v d : ℕ} (hu : u % 10 = 7) (hv : v % 10 = 7)
    (huLt : u < 10 ^ d) (hvLt : v < 10 ^ d)
    (h : u^3 ≡ v^3 [MOD 10^d]) : u = v := by
  rcases Nat.le_total u v with hle | hle
  · exact cube_ordered hu hv h hle hvLt
  · exact (cube_ordered hv hu h.symm hle huLt).symm

end RestrictedPrimePowers

namespace RestrictedPrimePowers

private theorem base_lt {p k n d e : ℕ} (hp : 0 < p) (hk : e ≤ k)
    (hn : n ≤ d*e) (hm : p^k < 10^n) : p < 10^d := by
  by_contra! h
  have ha : 10^n ≤ (10^d)^e := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hn
  exact (Nat.not_le_of_gt hm) (ha.trans ((Nat.pow_le_pow_left h e).trans
    (Nat.pow_le_pow_right hp hk)))

private theorem exponent_lt {p k n : ℕ} (hp : 2 ≤ p) (hn : 0 < n)
    (hm : p^k < 10^n) : k < 4*n := by
  by_contra! h
  have ha : 10^n ≤ 2^(4*n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) n
  exact (Nat.not_le_of_gt hm) (ha.trans ((Nat.pow_le_pow_right (by decide) h).trans
    (Nat.pow_le_pow_left hp k)))

end RestrictedPrimePowers

open RestrictedPrimePowers in
theorem OMA.solution : OMA.R_oeis_a036937_R1_H2_R1.H2 := by
  classical
  intro n hn
  let d := (n+2)/3
  let e := (n+4)/5
  let A := (Finset.range (10 ^ n)).filter fun m =>
    (Nat.digits 10 m).length = n ∧ ∀ x ∈ Nat.digits 10 m, x = 2 ∨ x = 3
  let B := (Finset.range (10^d)).filter fun p => p.Prime ∧ p^3 ∈ A
  let suffix := fun p : ℕ => (Nat.digits 10 (p^3)).take d
  have binfo {p : ℕ} (h : p ∈ B) :
      p < 10^d ∧ p.Prime ∧ (Nat.digits 10 (p^3)).length = n ∧
        ∀ x ∈ Nat.digits 10 (p^3), x = 2 ∨ x = 3 := by
    obtain ⟨hb, hp, hm⟩ := Finset.mem_filter.mp h
    exact ⟨Finset.mem_range.mp hb, hp, (Finset.mem_filter.mp hm).2⟩
  have bend {p : ℕ} (h : p ∈ B) : p % 10 = 7 := by
    obtain ⟨_,hp,_,hw⟩ := binfo h
    exact cube_ends_seven hp (last_digit (pow_pos hp.pos _) hw)
  have hcard : B.card ≤ 2^d := by
    apply le_trans (Finset.card_le_card_of_injOn (s := B) (t := words d) suffix ?_ ?_) (words_card d)
    · intro p hp
      obtain ⟨_,_,hl,hw⟩ := binfo hp
      have hs : (suffix p).length = d := by
        simp only [suffix, List.length_take, hl]
        dsimp [d]
        omega
      rw [← hs]
      exact mem_words _ (fun x hx => hw x (List.mem_of_mem_take hx))
    · intro u hu v hv h
      apply cube_eq (bend hu) (bend hv) (binfo hu).1 (binfo hv).1
      change u^3 % 10^d = v^3 % 10^d
      simpa only [Nat.self_mod_pow_eq_ofDigits_take d _ (by decide : 2 ≤ 10)] using
        (show Nat.ofDigits 10 (suffix u) = Nat.ofDigits 10 (suffix v) from congrArg _ h)
  let pairs := (Finset.range (10^e)) ×ˢ (Finset.range (4*n))
  let big := pairs.image fun t : ℕ × ℕ => t.1 ^ t.2
  let small := B.image fun p => p^3
  have cover : (A.filter fun m => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p^k = m) ⊆ small ∪ big := by
    intro m hm
    obtain ⟨hmA,p,k,hp,hk,rfl⟩ := Finset.mem_filter.mp hm
    obtain ⟨hr,_,hw⟩ := Finset.mem_filter.mp hmA
    have hlt := Finset.mem_range.mp hr
    have hlast := last_digit (pow_pos hp.pos k) hw
    have h2 : k ≠ 2 := by
      rintro rfl
      exact square_excluded p hlast
    have h4 : k ≠ 4 := by
      rintro rfl
      apply square_excluded (p^2)
      simpa only [← pow_mul] using hlast
    by_cases h3 : k = 3
    · subst k
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp, hmA⟩, rfl⟩
      exact base_lt hp.pos (le_refl 3) (by dsimp [d]; omega) hlt
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(p,k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, rfl⟩
      · exact base_lt hp.pos (show 5 ≤ k by omega) (by dsimp [e]; omega) hlt
      · exact exponent_lt hp.two_le (by omega) hlt
  calc
    _ ≤ (small ∪ big).card := Finset.card_le_card cover
    _ ≤ small.card + big.card := Finset.card_union_le _ _
    _ ≤ B.card + pairs.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ 2^d + (4*n)*10^e := by simpa [pairs, Nat.mul_comm] using Nat.add_le_add_right hcard pairs.card
