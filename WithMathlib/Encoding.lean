import WithMathlib.Line

/-!
Realise a finite complex of B-bimodules as the ordinary bimodule used
by the construction.  Entries of the matrix algebra are arbitrary elements
of B; commutativity of B is not used.  `via_arrow` recovers the differential.
-/
namespace Han.Encoding
open MulOpposite TrivSqZeroExt Han.Line
universe u v
variable {B : Type u} [Ring B] {d : ℕ}
variable (Q : Fin (d+1) → Type v) [∀ i, AddCommGroup (Q i)]
    [∀ i, Module B (Q i)] [∀ i, Module Bᵐᵒᵖ (Q i)]


/-- A finite complex in coordinates. `next` gives the components of its
differential evaluated on a vector, with zero in the last component. -/
def next (δ : ∀ i : Fin d, Q i.succ → Q i.castSucc)
    (x : ∀ i, Q i) : ∀ i, Q i :=
  Fin.lastCases 0 (fun i => δ i (x i.succ))

structure Complex (B : Type u) [Ring B] {d : ℕ} (Q : Fin (d+1) → Type v)
    [∀ i, AddCommGroup (Q i)] [∀ i, Module B (Q i)] [∀ i, Module Bᵐᵒᵖ (Q i)] where
  δ : ∀ i : Fin d, Q i.succ → Q i.castSucc
  add : ∀ i x y, δ i (x+y) = δ i x + δ i y
  left : ∀ i (b : B) x, δ i (b • x) = b • δ i x
  right : ∀ i (b : B) x, δ i (op b • x) = op b • δ i x
  sq : ∀ i x, δ i (next Q δ x i.succ) = 0

variable {Q}
variable (c : Complex B Q)

def weight (t : S B d) : Fin (d+1) → B :=
  Fin.lastCases 0 t.snd

def act (x : ∀ i, Q i) (t : S B d) : ∀ i, Q i :=
  fun i => op (t.fst i) • x i + op (weight t i) • next Q c.δ x i

theorem δ_zero (i : Fin d) : c.δ i 0 = 0 := by
  simpa using c.left i 0 0

theorem δ_act (x : ∀ i, Q i) (t : S B d) (i : Fin d) :
    c.δ i (act c x t i.succ) = op (t.fst i.succ) • c.δ i (x i.succ) := by
  simp [act, c.add, c.right, c.sq]

theorem act_mul (x : ∀ i, Q i) (t u : S B d) :
    act c (act c x t) u = act c x (t * u) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [act, next, weight, diag_mul, mul_smul]
  | cast i =>
    have h := δ_act c x t i
    simp only [act] at h
    simp only [act, next, weight, Fin.lastCases_castSucc, diag_mul, off_mul,
      op_add, op_mul, add_smul, smul_add, mul_smul]
    simp only [next, weight] at h
    rw [h, add_assoc, add_comm (op (u.fst _) • op (t.snd _) • _)]

theorem act_one (x : ∀ i, Q i) : act c x 1 = x := by
  funext i
  cases i using Fin.lastCases <;> simp [act, next, weight]

theorem act_vertex (x : ∀ i, Q i) (j i : Fin (d+1)) :
    act c x (vertex B j) i = if i = j then x i else 0 := by
  cases i using Fin.lastCases <;> simp [act, next, weight] <;> split <;> simp

theorem via_arrow (x : ∀ i, Q i) (i : Fin d) :
    act c x (arrow B i) i.castSucc = c.δ i (x i.succ) := by
  simp [act, next, weight]

theorem off_arrow (x : ∀ i, Q i) (i : Fin d) (j : Fin (d+1))
    (hj : j ≠ i.castSucc) : act c x (arrow B i) j = 0 := by
  cases j using Fin.lastCases with
  | last => simp [act, next, weight]
  | cast j =>
    have h : j ≠ i := by rintro rfl; contradiction
    simp [act, next, weight, h]

/-- Tag the direct product with its differential. -/
def Total (_ : Complex B Q) := ∀ i, Q i
instance totalAdd : AddCommGroup (Total c) := inferInstanceAs (AddCommGroup (∀ i, Q i))
def coord (x : Total c) (i : Fin (d+1)) : Q i := x i

theorem act_add (x y : ∀ i, Q i) (t : S B d) :
    act c (x + y) t = act c x t + act c y t := by
  funext i
  cases i using Fin.lastCases <;>
    simp [act, weight, next, c.add, smul_add, add_add_add_comm]

instance totalRight : Module (S B d)ᵐᵒᵖ (Total c) where
  smul t x := act c x t.unop
  one_smul := act_one c
  mul_smul s t x := (act_mul c x t.unop s.unop).symm
  smul_zero t := by
    change act c 0 t.unop = 0
    funext i
    cases i using Fin.lastCases <;> simp [act, weight, next, δ_zero]
  smul_add t x y := act_add c x y t.unop
  add_smul s t x := by
    change act c x (s.unop + t.unop) = (act c x s.unop + act c x t.unop : ∀ i, Q i)
    funext i
    cases i using Fin.lastCases <;>
      simp [act, weight, next, add_smul, add_add_add_comm]
  zero_smul x := by
    change act c x 0 = 0
    funext i
    cases i using Fin.lastCases <;> simp [act, weight, next]

/-- The S-action on the left factors through projection at vertex zero. -/
def atZero : S B d →+* B :=
  (Pi.evalRingHom (fun _ => B) (0 : Fin (d+1))).comp
    (TrivSqZeroExt.fstHom ℕ (Vert B d) (Arr B d)).toRingHom

instance totalB : Module B (Total c) :=
  inferInstanceAs (Module B (∀ i, Q i))
instance totalLeft : Module (S B d) (Total c) := Module.compHom _ atZero

theorem left_via_zero (s : S B d) (m : Total c) : s • m = s.fst 0 • m := rfl

section Bimodule
variable [∀ i, SMulCommClass B Bᵐᵒᵖ (Q i)]
theorem act_comm (b : B) (x : ∀ i, Q i) (t : S B d) :
    b • act c x t = act c (b • x) t := by
  funext i
  cases i using Fin.lastCases <;> simp [act, weight, next, c.left, smul_add, smul_comm b]

instance compatible : SMulCommClass (S B d) (S B d)ᵐᵒᵖ (Total c) where
  smul_comm s t x := act_comm c (s.fst 0) x t.unop

abbrev A := TrivSqZeroExt (S B d) (Total c)
example : Ring (A c) := inferInstance
end Bimodule

theorem left_support (i : Fin (d+1)) (hi : i ≠ 0) (m : Total c) :
    vertex B i • m = 0 := by
  rw [left_via_zero, vdiag, if_neg (Ne.symm hi), zero_smul]

theorem right_support (i : Fin (d+1)) [Subsingleton (Q i)] (m : Total c) :
    op (vertex B i) • m = 0 := by
  suffices h : ∀ x : (∀ i, Q i), act c x (vertex B i) = 0 from h m
  intro x
  funext j
  rw [act_vertex]
  by_cases hj : j = i
  · subst j; exact Subsingleton.elim _ _
  · rw [if_neg hj]; rfl

end Han.Encoding
