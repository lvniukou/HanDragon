import WithMathlib.Line
import WithMathlib.Jacobson

/-!
## 直线代数的根及第二次平方零扩张

在 S = S B d 中，根的 n 项乘积在每个顶点的坐标属于 J(B)^n，
在每条箭头的坐标属于 J(B)^(n-1)。因此 J(B)^n = 0 推出 J(S)^(n+1) = 0。
若左 S 作用经一个顶点的投影分解，则 J(S)^n M = 0。
这两个结论一起给出 J(S ⋉ M)^(2n+1) = 0。
-/

namespace Han.Line

variable {B : Type*} [Ring B] {d n : ℕ}

/-- 根的成员条件等价于所有顶点坐标都在 J(B) 中。箭头坐标任意。 -/
theorem mem_jacobson_iff_diag (x : S B d) :
    x ∈ Ring.jacobson (S B d) ↔ ∀ j, x.fst j ∈ Ring.jacobson B := by
  rw [Han.Jacobson.mem_jacobson_iff_fst]
  simp only [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff, Ideal.mem_bot]
  constructor
  · intro h j y
    obtain ⟨z, hz⟩ := h (fun _ => y)
    exact ⟨z j, congrFun hz j⟩
  · intro h y
    choose z hz using fun j => h j (y j)
    exact ⟨z, funext hz⟩

theorem diag_prod_mem_pow (xs : List (S B d))
    (hx : ∀ x ∈ xs, x ∈ Ring.jacobson (S B d)) (j : Fin (d+1)) :
    xs.prod.fst j ∈ Ring.jacobson B ^ xs.length := by
  induction xs with
  | nil => simp [Submodule.pow_zero]
  | cons x xs ih =>
    rw [List.prod_cons, diag_mul, List.length_cons, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul ((mem_jacobson_iff_diag x).mp (hx x (by simp)) j)
      (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem off_prod_mem_pow (xs : List (S B d))
    (hx : ∀ x ∈ xs, x ∈ Ring.jacobson (S B d)) (i : Fin d) :
    xs.prod.snd i ∈ Ring.jacobson B ^ (xs.length - 1) := by
  induction xs with
  | nil => simp [Submodule.pow_zero]
  | cons x xs ih =>
    rw [List.prod_cons, off_mul, List.length_cons, Nat.succ_sub_one]
    have hs : ∀ y ∈ xs, y ∈ Ring.jacobson (S B d) :=
      fun y hy => hx y (List.mem_cons_of_mem _ hy)
    apply Ideal.add_mem
    · have h := Ideal.mul_mem_mul
        ((mem_jacobson_iff_diag x).mp (hx x (by simp)) i.succ) (ih hs)
      rw [← Ideal.IsTwoSided.pow_succ] at h
      exact Ideal.pow_le_pow_right (by omega) h
    · exact Ideal.mul_mem_left _ _ (diag_prod_mem_pow xs hs i.castSucc)

/-- 系数环根的零幂界在直线代数中至多增加一。 -/
theorem jacobson_pow_succ_eq_bot (d : ℕ) (hB : Ring.jacobson B ^ n = ⊥) :
    Ring.jacobson (S B d) ^ (n + 1) = ⊥ := by
  rw [eq_bot_iff, Han.Jacobson.pow_le_iff_products]
  intro xs hlen hx
  rw [Ideal.mem_bot]
  apply TrivSqZeroExt.ext
  · funext j
    have h := diag_prod_mem_pow xs hx j
    rw [hlen] at h
    have hz := Ideal.pow_le_pow_right (Nat.le_succ n) h
    rw [hB, Ideal.mem_bot] at hz
    exact hz
  · funext i
    have h := off_prod_mem_pow xs hx i
    rw [hlen, Nat.succ_sub_one, hB, Ideal.mem_bot] at h
    exact h

theorem jacobson_pow_five_eq_bot (d : ℕ) (hB : Ring.jacobson B ^ 4 = ⊥) :
    Ring.jacobson (S B d) ^ 5 = ⊥ :=
  jacobson_pow_succ_eq_bot d hB

variable {M : Type*} [AddCommGroup M] [Module (S B d) M]

/-- 只需顶点投影的核杀死 M。此处无需右作用。 -/
theorem jacobson_pow_le_annihilator (j : Fin (d+1)) (hB : Ring.jacobson B ^ n = ⊥)
    (hM : ∀ x : S B d, x.fst j = 0 → ∀ m : M, x • m = 0) :
    Ring.jacobson (S B d) ^ n ≤ Module.annihilator (S B d) M := by
  rw [Han.Jacobson.pow_le_iff_products]
  intro xs hlen hx
  have h := diag_prod_mem_pow xs hx j
  rw [hlen, hB, Ideal.mem_bot] at h
  exact Module.mem_annihilator.mpr (hM xs.prod h)

theorem jacobson_pow_four_smul_eq_bot [Module B M] (hB : Ring.jacobson B ^ 4 = ⊥)
    (hM : ∀ (x : S B d) (m : M), x • m = x.fst 0 • m) :
    Ring.jacobson (S B d) ^ 4 • (⊤ : Submodule (S B d) M) = ⊥ := by
  rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
  apply jacobson_pow_le_annihilator 0 hB
  intro x hx m
  rw [hM, hx, zero_smul]

variable [Module (S B d)ᵐᵒᵖ M] [SMulCommClass (S B d) (S B d)ᵐᵒᵖ M]

theorem jacobson_ext_pow_eq_bot (j : Fin (d+1)) (hB : Ring.jacobson B ^ n = ⊥)
    (hM : ∀ x : S B d, x.fst j = 0 → ∀ m : M, x • m = 0) :
    Ring.jacobson (TrivSqZeroExt (S B d) M) ^ (2 * n + 1) = ⊥ := by
  rw [show 2 * n + 1 = (n + 1) + n by omega]
  exact Han.Jacobson.jacobson_pow_eq_bot (jacobson_pow_succ_eq_bot d hB)
    (jacobson_pow_le_annihilator j hB hM)

/-- 左作用经第零个顶点分解时，只需系数环的根四次幂为零。 -/
theorem jacobson_ext_pow_nine_eq_bot [Module B M] (hB : Ring.jacobson B ^ 4 = ⊥)
    (hM : ∀ (x : S B d) (m : M), x • m = x.fst 0 • m) :
    Ring.jacobson (TrivSqZeroExt (S B d) M) ^ 9 = ⊥ :=
  Han.Jacobson.jacobson_pow_of_smul_eq_bot (jacobson_pow_five_eq_bot d hB)
    (jacobson_pow_four_smul_eq_bot hB hM)

end Han.Line
