import WithMathlib.Encoding
import WithMathlib.Quiver
import WithMathlib.LineRadical
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Concrete consequences of the bimodule action, with no geometric assumptions. -/
namespace Han.Encoding
open Han.Line Han.Girth TrivSqZeroExt MulOpposite
universe u v
variable {B : Type u} [Ring B] {d r : ℕ} {Q : Fin (d+1) → Type v}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module B (Q i)] [∀ i, Module Bᵐᵒᵖ (Q i)]
variable (c : Complex B Q)

theorem supported (hQ : ∀ i : Fin (d+1), i.val < r → Subsingleton (Q i)) :
    Quiver.Supported B d r (Total c) where
  left := left_support c
  right i hi := by
    let _ := hQ i hi
    exact right_support c i

variable [∀ i, SMulCommClass B Bᵐᵒᵖ (Q i)]

theorem radical_bound (hB : Ring.jacobson B ^ 4 = ⊥) :
    Ring.jacobson (A c) ^ 9 = ⊥ :=
  jacobson_ext_pow_nine_eq_bot hB (left_via_zero c)

theorem girth_bound {I k : Type*} [Field k] {e : I → B} {rank : I → ℕ}
    (hQ : ∀ i : Fin (d+1), i.val < r → Subsingleton (Q i)) (hr : 0 < r)
    (hb : Quiver.Ranked e rank) (he : ∀ i, IsIdempotentElem (e i))
    (φ : ∀ i, (he i).Corner ≃+* k) :
    GirthAtLeast (Quiver.GabrielArrow (M := Total c) (d := d) e) (r + 1) :=
  Quiver.gabriel_girth hb (supported c hQ) hr he φ

def projection : A c →+* S B d := (fstHom ℕ (S B d) (Total c)).toRingHom
abbrev squareIdeal := RingHom.ker (projection c)

theorem ideal_square_zero : squareIdeal c ^ 2 = ⊥ := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, Submodule.pow_succ, Submodule.pow_one, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  have h₁ : x.fst = 0 := hx
  have h₂ : y.fst = 0 := hy
  rw [Ideal.mem_bot]
  apply TrivSqZeroExt.ext <;> simp [h₁, h₂]

def quotientEquiv : (A c ⧸ squareIdeal c) ≃+* S B d :=
  RingHom.quotientKerEquivOfRightInverse (f := projection c)
    (g := fun x => inl x) (fun _ => rfl)

end Han.Encoding
