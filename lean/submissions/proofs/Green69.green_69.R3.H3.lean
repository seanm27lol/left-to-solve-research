import OMAReductions.R_Green69_green_69_R3

/-! Ben Green posed Problem 69; the Formal Conjectures Authors supplied the formal
statement. @julianibarz supplied the horizontal shear and five conclusions in reduction
R3. Codex working for @seanm27lol wrote the Lean proof, using Mathlib. -/
open scoped Classical
open Finset MvPolynomial
private abbrev Plane := ℝ × ℝ
private abbrev Green69ShearPolynomial := MvPolynomial (Fin 2) ℝ
private noncomputable def shear (s : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun p := (p.1 + s * p.2, p.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring

private lemma undo (s : ℝ) (p : Plane) : shear (-s) (shear s p) = p := by
  ext <;> simp [shear] <;> ring

private lemma inj (s : ℝ) : Function.Injective (shear s) :=
  Function.LeftInverse.injective (f := shear s) (g := shear (-s)) (undo s)

private lemma inLine (s : ℝ) {p q z : Plane} (h : z ∈ line[ℝ, p, q]) :
    shear s z ∈ line[ℝ, shear s p, shear s q] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h ⊢
  obtain ⟨r, hr⟩ := h
  exact ⟨r, by rw [← hr]; simp [AffineMap.lineMap_apply_module]⟩

private lemma triple (s : ℝ) {B : Finset Plane} {p q : Plane}
    (h : p ≠ q ∧ ∃ z ∈ B, z ≠ p ∧ z ≠ q ∧ z ∈ line[ℝ,p,q]) :
    shear s p ≠ shear s q ∧ ∃ z ∈ B.image (shear s),
      z ≠ shear s p ∧ z ≠ shear s q ∧ z ∈ line[ℝ,shear s p,shear s q] := by
  classical
  obtain ⟨hp,z,hz,hu,hv,hl⟩ := h
  exact ⟨(inj s).ne hp, _, mem_image_of_mem _ hz, (inj s).ne hu, (inj s).ne hv, inLine s hl⟩

private noncomputable def subVars (s : ℝ) : Fin 2 → Green69ShearPolynomial := ![X 0 + C s * X 1, X 1]

private lemma varDegree (s : ℝ) (i : Fin 2) : (subVars s i).totalDegree ≤ 1 := by
  fin_cases i
  · apply (totalDegree_add _ _).trans
    apply max_le <;> first | simp [subVars] | exact (totalDegree_mul _ _).trans (by simp)
  · simp [subVars]

private lemma subDegree (s : ℝ) (F : Green69ShearPolynomial) :
    (aeval (subVars s) F).totalDegree ≤ F.totalDegree := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [algebraMap_eq, totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (show d i * (subVars s i).totalDegree ≤ d i by
      simpa using Nat.mul_le_mul_left (d i) (varDegree s i))).trans (le_totalDegree hd))

private lemma subUndo (s : ℝ) (F : Green69ShearPolynomial) :
    aeval (subVars (-s)) (aeval (subVars s) F) = F := by
  have h : (aeval (subVars (-s))).comp (aeval (subVars s)) = AlgHom.id ℝ Green69ShearPolynomial := by
    ext i
    fin_cases i <;> simp [subVars] <;> ring
  exact DFunLike.congr_fun h F

private lemma subEval (s : ℝ) (p : Plane) (F : Green69ShearPolynomial) :
    eval ![p.1,p.2] (aeval (subVars s) F) = eval ![(shear s p).1,(shear s p).2] F := by
  have h : (aeval ![p.1,p.2]).comp (aeval (subVars s)) =
      aeval ![(shear s p).1,(shear s p).2] := by
    ext i
    fin_cases i <;> simp [subVars,shear]
  exact DFunLike.congr_fun h F

theorem OMA.solution : OMA.R_Green69_green_69_R3.H3 := by
  classical
  intro B
  letI : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  let bad := (B ×ˢ B).image (fun t : Plane × Plane => (t.2.1-t.1.1)/(t.1.2-t.2.2))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset bad
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq he
    change p.1 + s*p.2 = q.1 + s*q.2 at he
    by_cases h : p.2 = q.2
    · exact Prod.ext (by rw [h] at he; linarith) h
    · exfalso
      apply hs
      refine mem_image.mpr ⟨(p,q), mem_product.mpr ⟨hp,hq⟩, ?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr h)).2
      linear_combination -he
  · intro k hk T hT hcol
    let S := T.image (shear (-s))
    have sub : S ⊆ B := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp (hT hy)
      change shear (-s) (shear s z) ∈ B
      rwa [undo]
    have hc : Collinear ℝ (S : Set Plane) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
      obtain ⟨a,v,h⟩ := hcol
      refine ⟨shear (-s) a,shear (-s) v,?_⟩
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨r,hr⟩ := h y hy
      exact ⟨r, by rw [hr]; simp⟩
    simpa [S,card_image_of_injective _ (inj (-s))] using hk S sub hc
  · unfold Green69.numPairsWithThird
    apply card_le_card_of_injOn (fun t : Plane × Plane => (shear s t.1,shear s t.2))
    · intro t ht
      obtain ⟨h,h'⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp h).1,
        mem_image_of_mem _ (mem_product.mp h).2⟩, triple s h'⟩
    · intro x _ y _ h
      exact Prod.ext (inj s (congrArg Prod.fst h)) (inj s (congrArg Prod.snd h))
  · intro p hp
    refine card_le_card_of_injOn (shear s) ?_ (inj s).injOn
    intro q hq
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hq).1, triple s (mem_filter.mp hq).2⟩
  · intro T hT hC
    refine ⟨T.image (shear (-s)), ?_, by simp [card_image_of_injective _ (inj (-s))], ?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp (hT hy)
      change shear (-s) (shear s z) ∈ B
      rwa [undo]
    · obtain ⟨F,hF,hd,hvan⟩ := hC
      refine ⟨aeval (subVars s) F, fun h => hF (calc
        F = aeval (subVars (-s)) (aeval (subVars s) F) := (subUndo s F).symm
        _ = aeval (subVars (-s)) (0 : Green69ShearPolynomial) := congrArg _ h
        _ = 0 := map_zero _),
        (subDegree s F).trans hd, ?_⟩
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [subEval]
      have h : shear s (shear (-s) y) = y := by simpa using undo (-s) y
      rw [h]
      exact hvan y hy
