import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Jacobson.Ideal

/-!
## 非交换平凡扩张的 Jacobson 根及其幂

取结合含幺环 S 和 S 双模 M。使用 Mathlib 的 TrivSqZeroExt、Ring.jacobson
和理想乘法。先从左逆判据推出 J(S ⋉ M) = J(S) ⊕ M，再在理想层面证明
J(S)^a = 0 和 J(S)^b M = 0 蕴含 J(S ⋉ M)^(a+b) = 0。
不要求 S 交换，也不要求左右作用相同。
-/

namespace Han.Jacobson

section Products

variable {R : Type*} [Ring R] {I K : Ideal R} [I.IsTwoSided]

theorem prod_mem_pow (xs : List R) (hx : ∀ x ∈ xs, x ∈ I) :
    xs.prod ∈ I ^ xs.length := by
  induction xs with
  | nil => simp [Submodule.pow_zero]
  | cons x xs ih =>
    rw [List.prod_cons, List.length_cons, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (hx x (by simp))
      (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))

/-- 逐项检验有序乘积就足以控制整个理想幂，包含其所有有限和。 -/
theorem pow_le_iff_products (n : ℕ) :
    I ^ n ≤ K ↔ ∀ xs : List R, xs.length = n → (∀ x ∈ xs, x ∈ I) → xs.prod ∈ K := by
  constructor
  · intro h xs hlen hx
    rw [← hlen] at h
    exact h (prod_mem_pow xs hx)
  · intro h
    induction n generalizing K with
    | zero =>
      rw [Submodule.pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact h [] rfl (by simp)
    | succ n ih =>
      rw [Submodule.pow_succ, Ideal.mul_le]
      intro y hy x hx
      -- 右乘固定元素 x 是左 R 线性的，故可对 K 的原像用归纳假设。
      refine ih (K := Submodule.comap (LinearMap.toSpanSingleton R R x) K) ?_ hy
      intro xs hlen hs
      change xs.prod * x ∈ K
      have ht := h (xs ++ [x]) (by simp [hlen]) (by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hs z hz
        · exact List.mem_singleton.mp hz ▸ hx)
      simpa using ht

private theorem mem_iff_left_inv {x : R} :
    x ∈ Ring.jacobson R ↔ ∀ y : R, ∃ z : R, z * (y * x + 1) = 1 := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  simp only [Ideal.mem_bot, sub_eq_zero, mul_add, mul_one, mul_assoc]

end Products

variable {S M : Type*} [Ring S] [AddCommGroup M]
  [Module S M] [Module Sᵐᵒᵖ M] [SMulCommClass S Sᵐᵒᵖ M]

/-- 第一分量精确判定根的成员资格。反向使用扩张中显式构造的左逆。 -/
theorem mem_jacobson_iff_fst (x : TrivSqZeroExt S M) :
    x ∈ Ring.jacobson (TrivSqZeroExt S M) ↔ x.fst ∈ Ring.jacobson S := by
  rw [mem_iff_left_inv, mem_iff_left_inv]
  constructor
  · intro h y
    obtain ⟨z, hz⟩ := h (TrivSqZeroExt.inl y)
    exact ⟨z.fst, congrArg TrivSqZeroExt.fst hz⟩
  · intro h y
    obtain ⟨z, hz⟩ := h y.fst
    exact ⟨_, TrivSqZeroExt.mul_left_eq_one z (y * x + 1) hz⟩

theorem jacobson_eq_comap :
    Ring.jacobson (TrivSqZeroExt S M) =
      Ideal.comap (TrivSqZeroExt.fstHom ℕ S M).toRingHom (Ring.jacobson S) :=
  SetLike.ext fun x => mem_jacobson_iff_fst x

theorem fst_mem_jacobson_pow {n : ℕ} {x : TrivSqZeroExt S M}
    (hx : x ∈ Ring.jacobson (TrivSqZeroExt S M) ^ n) :
    x.fst ∈ Ring.jacobson S ^ n := by
  have h : Ring.jacobson (TrivSqZeroExt S M) ^ n ≤
      Ideal.comap (TrivSqZeroExt.fstHom ℕ S M).toRingHom (Ring.jacobson S ^ n) := by
    rw [pow_le_iff_products]
    intro xs hlen hs
    change xs.prod.fst ∈ Ring.jacobson S ^ n
    rw [TrivSqZeroExt.fst_list_prod, ← hlen, ← List.length_map (f := TrivSqZeroExt.fst)]
    apply prod_mem_pow
    intro s hmem
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmem
    exact (mem_jacobson_iff_fst y).mp (hs y hy)
  exact h hx

/-- 前 b 项的第一分量杀死 M，后 a 项的第一分量为零。 -/
theorem jacobson_pow_eq_bot {a b : ℕ}
    (hS : Ring.jacobson S ^ a = ⊥)
    (hM : Ring.jacobson S ^ b ≤ Module.annihilator S M) :
    Ring.jacobson (TrivSqZeroExt S M) ^ (a + b) = ⊥ := by
  rw [Nat.add_comm, Ideal.IsTwoSided.pow_add, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  have hzero := fst_mem_jacobson_pow hy
  rw [hS, Ideal.mem_bot] at hzero
  have hkill : x.fst • y.snd = 0 :=
    Module.mem_annihilator.mp (hM (fst_mem_jacobson_pow hx)) y.snd
  rw [Ideal.mem_bot]
  apply TrivSqZeroExt.ext <;> simp [hzero, hkill]

/-- 用整个左模的子模乘法直接表述 J(S)^b M = 0。 -/
theorem jacobson_pow_of_smul_eq_bot {a b : ℕ}
    (hS : Ring.jacobson S ^ a = ⊥)
    (hM : Ring.jacobson S ^ b • (⊤ : Submodule S M) = ⊥) :
    Ring.jacobson (TrivSqZeroExt S M) ^ (a + b) = ⊥ := by
  apply jacobson_pow_eq_bot hS
  rw [← Submodule.annihilator_top, Submodule.le_annihilator_iff]
  exact hM

/-- 在原构造的两个幂条件下，扩张环的 Jacobson 根的九次幂是零理想。 -/
theorem jacobson_pow_nine_eq_bot
    (hS : Ring.jacobson S ^ 5 = ⊥)
    (hM : Ring.jacobson S ^ 4 ≤ Module.annihilator S M) :
    Ring.jacobson (TrivSqZeroExt S M) ^ 9 = ⊥ :=
  jacobson_pow_eq_bot hS hM

theorem prod_nine_eq_zero
    (hS : Ring.jacobson S ^ 5 = ⊥)
    (hM : Ring.jacobson S ^ 4 ≤ Module.annihilator S M)
    (xs : List (TrivSqZeroExt S M)) (hlen : xs.length = 9)
    (hx : ∀ x ∈ xs, x ∈ Ring.jacobson (TrivSqZeroExt S M)) :
    xs.prod = 0 := by
  have h := prod_mem_pow xs hx
  rw [hlen, jacobson_pow_nine_eq_bot hS hM, Ideal.mem_bot] at h
  exact h

/-- 也可直接给出 S 中五项乘积及四项乘积对 M 的作用，无须另证理想生成的等式。 -/
theorem jacobson_pow_nine_of_products
    (hS : ∀ xs : List S, xs.length = 5 → (∀ x ∈ xs, x ∈ Ring.jacobson S) → xs.prod = 0)
    (hM : ∀ xs : List S, xs.length = 4 → (∀ x ∈ xs, x ∈ Ring.jacobson S) →
      ∀ m : M, xs.prod • m = 0) :
    Ring.jacobson (TrivSqZeroExt S M) ^ 9 = ⊥ := by
  apply jacobson_pow_nine_eq_bot
  · rw [eq_bot_iff, pow_le_iff_products]
    exact fun xs hlen hx => Ideal.mem_bot.mpr (hS xs hlen hx)
  · rw [pow_le_iff_products]
    exact fun xs hlen hx => Module.mem_annihilator.mpr (hM xs hlen hx)

end Han.Jacobson
