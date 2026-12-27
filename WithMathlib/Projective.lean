import WithMathlib.Line
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Exact.Basic

/-!
# 直线代数的有限投射分解

令 S 为系数环 B 上的根平方零直线代数。左理想 S eᵢ 是左正则模的直和因子。
右乘箭给出相邻投射项之间的 S 线性映射，取第 0 层对角坐标给出增广。
证明在每个中间项正合，最左侧映射为单射，增广为满射。
-/

namespace Han.Line

open TrivSqZeroExt

variable (B : Type*) [Ring B] {d : ℕ}

/-- 左理想 S eᵢ，定义为右乘 eᵢ 的不动点。 -/
def layer (i : Fin (d + 1)) : Submodule (S B d) (S B d) where
  carrier := {x | onLayer i x}
  zero_mem' := zero_mul _
  add_mem' := by
    intro x y hx hy
    change x * vertex B i = x at hx
    change y * vertex B i = y at hy
    change (x + y) * vertex B i = x + y
    rw [add_mul, hx, hy]
  smul_mem' := by
    intro s x hx
    change x * vertex B i = x at hx
    change s * x * vertex B i = s * x
    rw [mul_assoc, hx]

def projectLayer (i : Fin (d + 1)) : S B d →ₗ[S B d] layer B i where
  toFun x := ⟨x * vertex B i, onLayer_project i x⟩
  map_add' x y := Subtype.ext (add_mul x y _)
  map_smul' s x := Subtype.ext (mul_assoc s x _)

theorem projectLayer_split (i : Fin (d + 1)) :
    (projectLayer B i).comp (layer B i).subtype = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext x.2

theorem layer_projective (i : Fin (d + 1)) : Module.Projective (S B d) (layer B i) :=
  Module.Projective.of_split (layer B i).subtype (projectLayer B i) (projectLayer_split B i)

theorem layer_finite (i : Fin (d + 1)) : Module.Finite (S B d) (layer B i) :=
  Module.Finite.of_surjective (projectLayer B i) fun x => ⟨x.1, Subtype.ext x.2⟩

/-- 右乘第 i 支箭，把 S e_{i+1} 映入 S eᵢ。 -/
def boundary (i : Fin d) : layer B i.succ →ₗ[S B d] layer B i.castSucc where
  toFun x := ⟨x.1 * arrow B i, differential_lands i x.1⟩
  map_add' x y := Subtype.ext (add_mul x.1 y.1 _)
  map_smul' s x := Subtype.ext (mul_assoc s x.1 _)

theorem boundary_zero_iff (i : Fin d) (x : layer B i.succ) :
    boundary B i x = 0 ↔ x.1.fst i.succ = 0 := by
  rw [← differential_kernel]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem boundary_range_iff (i : Fin d) (x : layer B i.castSucc) :
    x.1.fst i.castSucc = 0 ↔ x ∈ Set.range (boundary B i) := by
  rw [exact_step i x.1 x.2]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨⟨y, hy⟩, Subtype.ext h⟩
  · rintro ⟨y, h⟩
    exact ⟨y.1, y.2, congrArg Subtype.val h⟩

theorem boundary_exact (i : Fin d) :
    Function.Exact (boundary B i.succ) (boundary B i.castSucc) :=
  fun x => (boundary_zero_iff B i.castSucc x).trans (boundary_range_iff B i.succ x)

theorem boundary_squared (i : Fin d) :
    (boundary B i.castSucc).comp (boundary B i.succ) = 0 :=
  (boundary_exact B i).linearMap_comp_eq_zero

theorem boundary_top_injective (d : ℕ) :
    Function.Injective (boundary B (Fin.last d)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact Subtype.ext (top_injective x.1 x.2 ((boundary_zero_iff B _ x).mp hx))

/-- 在第 i 层经取对角坐标的环同态得到的左 S 模 B。 -/
def Fiber (_ : Fin (d + 1)) := B

instance fiberAdd (i : Fin (d + 1)) : AddCommGroup (Fiber B i) :=
  inferInstanceAs (AddCommGroup B)

def diagHom (i : Fin (d + 1)) : S B d →+* B where
  toFun x := x.fst i
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance fiberModule (i : Fin (d + 1)) : Module (S B d) (Fiber B i) :=
  Module.compHom B (diagHom B i)

def diagonal (i : Fin (d + 1)) : layer B i →ₗ[S B d] Fiber B i where
  toFun x := x.1.fst i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem diagonal_surjective (i : Fin (d + 1)) : Function.Surjective (diagonal B i) := by
  intro b
  let x : S B d := inl (fun _ => b)
  refine ⟨projectLayer B i x, ?_⟩
  change (x * vertex B i).fst i = (b : B)
  rw [diag_mul, vdiag, if_pos rfl, mul_one]
  rfl

theorem diagonal_top_injective (d : ℕ) : Function.Injective (diagonal B (Fin.last d)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  exact Subtype.ext (top_injective x.1 x.2 h)

theorem diagonal_exact (i : Fin d) :
    Function.Exact (boundary B i) (diagonal B i.castSucc) :=
  fun x => boundary_range_iff B i x

abbrev augmentation (d : ℕ) := diagonal B (0 : Fin (d + 1))

/-- 只有第 0 层时，增广本身即为双射。 -/
theorem augmentation_zero_bijective : Function.Bijective (augmentation B 0) :=
  ⟨diagonal_top_injective B 0, diagonal_surjective B _⟩

/-- 最高层为 d+1 时的有限投射分解，包含两个端点与全部中间项。 -/
theorem projective_resolution (d : ℕ) :
    (∀ i : Fin (d + 2), Module.Projective (S B (d + 1)) (layer B i) ∧
      Module.Finite (S B (d + 1)) (layer B i)) ∧
    Function.Injective (boundary B (Fin.last d)) ∧
    (∀ i : Fin d, Function.Exact (boundary B i.succ) (boundary B i.castSucc)) ∧
    Function.Exact (boundary B (0 : Fin (d + 1))) (augmentation B (d + 1)) ∧
    Function.Surjective (augmentation B (d + 1)) :=
  ⟨fun i => ⟨layer_projective B i, layer_finite B i⟩,
    boundary_top_injective B d, boundary_exact B, diagonal_exact B _, diagonal_surjective B _⟩

end Han.Line
