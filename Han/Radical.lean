import Std

/-!
## 平方零扩张中的乘积界

在平凡扩张 S ⋉ M 中，令 J = I ⊕ M。若 I^a = 0 且 I^b M = 0，
则 J 的任意 a+b 项乘积都为零。前 b 项的标量分量作用在 M 上为零，
后 a 项的标量分量为零。这个分块次序无需假定 M I^b = 0。

下面把理想幂的条件表述为相应长度的所有单项乘积为零。
证明对任意子集 I 都成立，不需要 I 对加法或乘法封闭。
-/

namespace Han.Radical

universe u v w

/-- 仅列出证明用到的环和双模恒等式。左右作用分别记作 left 和 right。 -/
structure Actions (S : Type u) (M : Type v)
    [Mul S] [OfNat S 0] [OfNat S 1] [Add M] [OfNat M 0] where
  left : S → M → M
  right : M → S → M
  mul_assoc : ∀ s t r : S, (s * t) * r = s * (t * r)
  one_mul : ∀ s : S, 1 * s = s
  mul_one : ∀ s : S, s * 1 = s
  zero_mul : ∀ s : S, 0 * s = 0
  mul_zero : ∀ s : S, s * 0 = 0
  add_assoc : ∀ m n p : M, (m + n) + p = m + (n + p)
  zero_add : ∀ m : M, 0 + m = m
  add_zero : ∀ m : M, m + 0 = m
  one_left : ∀ m : M, left 1 m = m
  right_one : ∀ m : M, right m 1 = m
  zero_left : ∀ m : M, left 0 m = 0
  left_zero : ∀ s : S, left s 0 = 0
  zero_right : ∀ s : S, right 0 s = 0
  right_zero : ∀ m : M, right m 0 = 0
  left_add : ∀ s m n, left s (m + n) = left s m + left s n
  add_right : ∀ m n s, right (m + n) s = right m s + right n s
  left_mul : ∀ s t m, left (s * t) m = left s (left t m)
  right_mul : ∀ m s t, right (right m s) t = right m (s * t)
  commute : ∀ s m t, right (left s m) t = left s (right m t)

variable {S : Type u} {M : Type v}
  [Mul S] [OfNat S 0] [OfNat S 1] [Add M] [OfNat M 0]
  (A : Actions S M)

/-- (s,m)(t,n) = (st, s·n + m·t). -/
def mul (x y : S × M) : S × M :=
  (x.1 * y.1, A.left x.1 y.2 + A.right x.2 y.1)

theorem mul_assoc (x y z : S × M) :
    mul A (mul A x y) z = mul A x (mul A y z) := by
  simp only [mul, A.mul_assoc, A.left_mul, A.add_right, A.commute,
    A.right_mul, A.left_add, A.add_assoc]

theorem one_mul (x : S × M) : mul A (1, 0) x = x := by
  simp only [mul, A.one_mul, A.one_left, A.zero_right, A.add_zero]

theorem mul_one (x : S × M) : mul A x (1, 0) = x := by
  simp only [mul, A.mul_one, A.left_zero, A.right_one, A.zero_add]

theorem zero_mul (x : S × M) : mul A (0, 0) x = (0, 0) := by
  simp only [mul, A.zero_mul, A.zero_left, A.zero_right, A.zero_add]

theorem square_zero (m n : M) : mul A (0, m) (0, n) = (0, 0) := by
  simp only [mul, A.zero_mul, A.zero_left, A.right_zero, A.zero_add]

def scalarProd (xs : List S) : S := xs.foldr (· * ·) 1

def product (xs : List (S × M)) : S × M := xs.foldr (mul A) (1, 0)

theorem product_fst (xs : List (S × M)) :
    (product A xs).1 = scalarProd (xs.map Prod.fst) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.1 * (product A xs).1 = x.1 * scalarProd (xs.map Prod.fst)
    rw [ih]

theorem product_append (xs ys : List (S × M)) :
    product A (xs ++ ys) = mul A (product A xs) (product A ys) := by
  induction xs with
  | nil => exact (one_mul A (product A ys)).symm
  | cons x xs ih =>
    change mul A x (product A (xs ++ ys)) =
      mul A (mul A x (product A xs)) (product A ys)
    rw [ih, mul_assoc]

/-- I^a = 0，逐个检验长度为 a 的乘积。 -/
def PowerZero (I : S → Prop) (a : Nat) : Prop :=
  ∀ xs : List S, xs.length = a → (∀ x ∈ xs, I x) → scalarProd xs = 0

/-- I^b M = 0，作用方向是左作用。 -/
def KillsLeft (I : S → Prop) (b : Nat) : Prop :=
  ∀ xs : List S, xs.length = b → (∀ x ∈ xs, I x) →
    ∀ m : M, A.left (scalarProd xs) m = 0

/-- I ⊕ M 的成员条件。 -/
def J (I : S → Prop) (x : S × M) : Prop := I x.1

variable {I : S → Prop} {a b : Nat}

omit [Mul S] [OfNat S 0] [OfNat S 1] [Add M] [OfNat M 0] in
private theorem all_fst {xs : List (S × M)} (hx : ∀ x ∈ xs, J I x) :
    ∀ s ∈ xs.map Prod.fst, I s := by
  intro s hs
  obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hs
  exact hx x hx'

private theorem cut {α : Type w} (xs : List α) (n : Nat) (hn : n ≤ xs.length) :
    ∃ ys zs : List α, xs = ys ++ zs ∧ ys.length = n := by
  refine ⟨xs.take n, xs.drop n, (List.take_append_drop n xs).symm, ?_⟩
  rw [List.length_take]
  exact Nat.min_eq_left hn

/-- J^(a+b) = 0。先取 b 个因子，再取 a 个因子。 -/
theorem product_zero (hI : PowerZero I a) (hM : KillsLeft A I b)
    (xs : List (S × M)) (hlen : xs.length = a + b) (hx : ∀ x ∈ xs, J I x) :
    product A xs = (0, 0) := by
  obtain ⟨ys, zs, rfl, hy⟩ := cut xs b (by omega)
  have hz : zs.length = a := by
    rw [List.length_append] at hlen
    omega
  have kill : ∀ m : M, A.left (product A ys).1 m = 0 := by
    rw [product_fst]
    exact hM _ (by rw [List.length_map, hy])
      (all_fst (fun x h => hx x (List.mem_append.mpr (Or.inl h))))
  have vanish : (product A zs).1 = 0 := by
    rw [product_fst]
    exact hI _ (by rw [List.length_map, hz])
      (all_fst (fun x h => hx x (List.mem_append.mpr (Or.inr h))))
  rw [product_append]
  simp only [mul, vanish, A.mul_zero, kill, A.right_zero, A.zero_add]

theorem product_zero_of_le (hI : PowerZero I a) (hM : KillsLeft A I b)
    (xs : List (S × M)) (hlen : a + b ≤ xs.length) (hx : ∀ x ∈ xs, J I x) :
    product A xs = (0, 0) := by
  obtain ⟨ys, zs, rfl, hy⟩ := cut xs (a + b) hlen
  have hzero := product_zero A hI hM ys hy
    (fun x h => hx x (List.mem_append.mpr (Or.inl h)))
  rw [product_append, hzero, zero_mul]

/-- I^5 = 0 且 I^4 M = 0 时，任意九项乘积为零。 -/
theorem product_nine_zero (hI : PowerZero I 5) (hM : KillsLeft A I 4)
    (xs : List (S × M)) (hlen : xs.length = 9) (hx : ∀ x ∈ xs, J I x) :
    product A xs = (0, 0) :=
  product_zero A hI hM xs hlen hx

/-- 有序因子表的任意二叉加括号方式及其乘积。 -/
inductive Bracketed : List (S × M) → S × M → Prop where
  | leaf (x : S × M) : Bracketed [x] x
  | join {xs ys : List (S × M)} {x y : S × M} :
      Bracketed xs x → Bracketed ys y → Bracketed (xs ++ ys) (mul A x y)

theorem bracketed_eq_product {xs : List (S × M)} {x : S × M}
    (h : Bracketed A xs x) : x = product A xs := by
  induction h with
  | leaf y => exact (mul_one A y).symm
  | join _ _ ih₁ ih₂ => rw [product_append, ih₁, ih₂]

theorem bracketed_zero (hI : PowerZero I a) (hM : KillsLeft A I b)
    {xs : List (S × M)} {x : S × M} (h : Bracketed A xs x)
    (hlen : a + b ≤ xs.length) (hx : ∀ y ∈ xs, J I y) :
    x = (0, 0) :=
  (bracketed_eq_product A h).trans (product_zero_of_le A hI hM xs hlen hx)

end Han.Radical
