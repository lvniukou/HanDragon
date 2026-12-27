import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
Coordinate model of the radical-square-zero line, with coefficients in any
unital ring B.  Vertex i+1 is the source and i is the target of arrow i.
There is no appeal to a path-algebra library or to a claimed tensor identity.
-/
namespace Han.Line
open MulOpposite TrivSqZeroExt
variable {B : Type*} [Ring B] {d : ℕ}

abbrev Vert (B : Type*) (d : ℕ) := Fin (d+1) → B
abbrev Arr (B : Type*) (d : ℕ) := Fin d → B
def src : Vert B d →+* Arr B d :=
  RingHom.pi fun i => Pi.evalRingHom _ i.succ
def tgt : Vert B d →+* Arr B d :=
  RingHom.pi fun i => Pi.evalRingHom _ i.castSucc

scoped instance leftAction : Module (Vert B d) (Arr B d) :=
  Module.compHom _ src
scoped instance rightAction : Module (Vert B d)ᵐᵒᵖ (Arr B d) :=
  Module.compHom _ (RingHom.op tgt)

scoped instance compatible : SMulCommClass (Vert B d) (Vert B d)ᵐᵒᵖ (Arr B d) where
  smul_comm x y a := by
    funext i
    exact (mul_assoc (x i.succ) (a i) (y.unop i.castSucc)).symm

abbrev S (B : Type*) (d : ℕ) := TrivSqZeroExt (Vert B d) (Arr B d)
example : Ring (S B d) := inferInstance

theorem diag_mul (x y : S B d) (i : Fin (d+1)) :
    (x*y).fst i = x.fst i * y.fst i := rfl
theorem off_mul (x y : S B d) (i : Fin d) :
    (x*y).snd i = x.fst i.succ * y.snd i + x.snd i * y.fst i.castSucc := rfl

def vertex (B : Type*) [Ring B] (j : Fin (d+1)) : S B d := inl (Pi.single j 1)
def arrow (B : Type*) [Ring B] (i : Fin d) : S B d := inr (Pi.single i 1)

@[simp] theorem vdiag (j k : Fin (d+1)) :
    (vertex B j).fst k = if k = j then 1 else 0 := Pi.single_apply _ _ _
@[simp] theorem voff (j : Fin (d+1)) (i : Fin d) : (vertex B j).snd i = 0 := rfl
@[simp] theorem adiag (j : Fin d) (i : Fin (d+1)) : (arrow B j).fst i = 0 := rfl
@[simp] theorem aoff (i j : Fin d) :
    (arrow B i).snd j = if j = i then 1 else 0 := Pi.single_apply _ _ _

theorem vertex_idem (i : Fin (d+1)) : vertex B i * vertex B i = vertex B i := by
  apply TrivSqZeroExt.ext <;> funext j
  · by_cases h : j = i <;> simp [diag_mul,h]
  · simp [off_mul]

theorem arrow_source (i : Fin d) : vertex B i.succ * arrow B i = arrow B i := by
  apply TrivSqZeroExt.ext <;> funext j
  · simp [diag_mul]
  · by_cases h : j = i <;> simp [off_mul,h]

theorem arrow_target (i : Fin d) : arrow B i * vertex B i.castSucc = arrow B i := by
  apply TrivSqZeroExt.ext <;> funext j
  · simp [diag_mul]
  · by_cases h : j = i <;> simp [off_mul,h]

theorem zero_paths (i j : Fin d) : arrow B i * arrow B j = 0 :=
  inr_mul_inr _ _ _

/-- The left ideal S e_i is the image of an idempotent endomorphism
of the free left regular module. -/
def onLayer (i : Fin (d+1)) (x : S B d) : Prop := x * vertex B i = x

theorem onLayer_project (i : Fin (d+1)) (x : S B d) :
    onLayer i (x * vertex B i) := by
  unfold onLayer
  rw [mul_assoc, vertex_idem]

theorem differential_lands (i : Fin d) (x : S B d) :
    onLayer i.castSucc (x * arrow B i) := by
  unfold onLayer
  rw [mul_assoc, arrow_target]

theorem differential_kernel (i : Fin d) (x : S B d) :
    x * arrow B i = 0 ↔ x.fst i.succ = 0 := by
  constructor
  · intro h
    have g := congrArg (fun z : S B d => z.snd i) h
    simpa [off_mul] using g
  · intro h
    apply TrivSqZeroExt.ext <;> funext j
    · simp [diag_mul]
    · by_cases hj : j = i <;> simp [off_mul,hj,h]

theorem exact_step (i : Fin d) (x : S B d) (hx : onLayer i.castSucc x) :
    x.fst i.castSucc = 0 ↔ ∃ y : S B d, onLayer i.succ y ∧ y * arrow B i = x := by
  constructor
  · intro h
    let t : S B d := inl (fun _ => x.snd i)
    refine ⟨t * vertex B i.succ, onLayer_project _ _, ?_⟩
    rw [mul_assoc, arrow_source]
    apply TrivSqZeroExt.ext <;> funext j
    · have g := congrArg (fun z : S B d => z.fst j) hx
      by_cases hj : j = i.castSucc
      · simp [diag_mul,hj,h]
      · simpa [diag_mul,hj] using g
    · have g := congrArg (fun z : S B d => z.snd j) hx
      by_cases hj : j = i
      · simp [off_mul,hj,t]
      · simpa [off_mul,hj] using g
  · rintro ⟨y, _, rfl⟩
    simp [diag_mul]

theorem top_injective (x : S B d) (hx : onLayer (Fin.last d) x)
    (h : x.fst (Fin.last d) = 0) : x = 0 := by
  apply TrivSqZeroExt.ext <;> funext j
  · have g := congrArg (fun z : S B d => z.fst j) hx
    by_cases hj : j = Fin.last d
    · simpa [hj] using h
    · simpa [diag_mul,hj] using g.symm
  · have g := congrArg (fun z : S B d => z.snd j) hx
    have ne : j.castSucc ≠ Fin.last d := by intro he; have := congrArg Fin.val he; simp at this; omega
    simpa [off_mul,ne] using g.symm

theorem augmentation_surjective (d : ℕ) (b : B) :
    ∃ x : S B d, onLayer 0 x ∧ x.fst 0 = b := by
  refine ⟨inl (fun _ => b) * vertex B 0, onLayer_project _ _, ?_⟩
  simp [diag_mul]

end Han.Line
