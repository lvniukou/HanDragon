import WithMathlib.Encoding
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
## 编码代数的有限维性

底层向量空间为 ((Fin (d+1) → B) × (Fin d → B)) × (∀ i, Q i)。
向量空间维数只需要逐分量的有限维性。若 B 是 k 代数且 Q i 的左右
B 作用均诱导给定的 k 作用，Mathlib 的两次平方零扩张都成为 k 代数。
-/

namespace Han.Encoding

open Han.Line MulOpposite

universe u v w

variable (k : Type w) [Field k] {B : Type u} [Ring B] {d : ℕ}
  {Q : Fin (d+1) → Type v} [∀ i, AddCommGroup (Q i)]
  [∀ i, Module B (Q i)] [∀ i, Module Bᵐᵒᵖ (Q i)] (c : Complex B Q)

section VectorSpaces

variable [∀ i, Module k (Q i)]

scoped instance (priority := low) totalScalar : Module k (Total c) :=
  inferInstanceAs (Module k (∀ i, Q i))

variable [Module k B] [FiniteDimensional k B] [∀ i, FiniteDimensional k (Q i)]

scoped instance finiteDimensionalTotal : FiniteDimensional k (Total c) :=
  inferInstanceAs (FiniteDimensional k (∀ i, Q i))

scoped instance finiteDimensionalS : FiniteDimensional k (S B d) :=
  inferInstanceAs (FiniteDimensional k ((Fin (d+1) → B) × (Fin d → B)))

scoped instance finiteDimensionalA : FiniteDimensional k (A c) :=
  inferInstanceAs (FiniteDimensional k (S B d × Total c))

theorem finrank_A :
    Module.finrank k (A c) =
      (2 * d + 1) * Module.finrank k B + ∑ i, Module.finrank k (Q i) := by
  change Module.finrank k (((Fin (d+1) → B) × (Fin d → B)) × (∀ i, Q i)) = _
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← add_mul, show d + 1 + d = 2 * d + 1 by omega]

end VectorSpaces

section Scalars

variable [Algebra k B]

scoped instance lineLeftTower : IsScalarTower k (Vert B d) (Arr B d) where
  smul_assoc a s x := by
    funext i
    exact smul_mul_assoc a (s i.succ) (x i)

scoped instance lineRightTower : IsScalarTower k (Vert B d)ᵐᵒᵖ (Arr B d) where
  smul_assoc a s x := by
    funext i
    exact mul_smul_comm a (x i) (s.unop i.castSucc)

example : Algebra k (S B d) := inferInstance

theorem weight_smul (a : k) (s : S B d) (i : Fin (d+1)) :
    weight (a • s) i = a • weight s i := by
  cases i using Fin.lastCases <;> simp [weight]

variable [∀ i, Module k (Q i)]

scoped instance totalLeftTower [∀ i, IsScalarTower k B (Q i)] :
    IsScalarTower k (S B d) (Total c) where
  smul_assoc a s x := by
    funext i
    exact smul_assoc a (s.fst 0) (coord c x i)

/-- B 线性自动给出微分的 k 线性。 -/
theorem delta_smul [∀ i, IsScalarTower k B (Q i)] (a : k) (i : Fin d) (x : Q i.succ) :
    c.δ i (a • x) = a • c.δ i x := by
  rw [← algebraMap_smul B a x, c.left, algebraMap_smul]

scoped instance totalRightTower [∀ i, IsScalarTower k Bᵐᵒᵖ (Q i)] :
    IsScalarTower k (S B d)ᵐᵒᵖ (Total c) where
  smul_assoc a s x := by
    change act c x (a • s.unop) = (a • act c x s.unop : ∀ i, Q i)
    funext i
    simp only [act, Pi.smul_apply, TrivSqZeroExt.fst_smul, weight_smul,
      MulOpposite.op_smul, smul_assoc, smul_add]

variable [∀ i, SMulCommClass B Bᵐᵒᵖ (Q i)]
  [∀ i, IsScalarTower k B (Q i)] [∀ i, IsScalarTower k Bᵐᵒᵖ (Q i)]

/-- 两次使用 Mathlib 的平凡扩张代数实例。打开 Han.Line 和 Han.Encoding
后，可直接用类型类推断取得这个代数结构。 -/
abbrev algebraA : Algebra k (A c) := inferInstance

theorem algebraMap_diag (a : k) (i : Fin (d+1)) :
    (algebraMap k (A c) a).fst.fst i = algebraMap k B a := rfl

theorem algebraMap_off (a : k) : (algebraMap k (A c) a).fst.snd = 0 := rfl

theorem algebraMap_total (a : k) : (algebraMap k (A c) a).snd = 0 := rfl

end Scalars

end Han.Encoding
