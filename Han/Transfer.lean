import Han.Projection
import Han.Recurrence

/-!
Composition of the projector calculation with the graded argument.
This is a reduction theorem. All external hypotheses are in `Calculus`,
`Witness`, `Setup`, `Interpretation`. None is installed as an axiom.
-/
namespace Han
open Projection Projection.Site Recurrence

universe u
/-- Forget the connective constraint on S-S complexes. The natural inclusion
preserves the tensor product, takes M to V ⊗ U and reflects acyclicity
in the direction needed for detection. -/
structure Interpretation {K : Calculus.{u}} (w : Witness K) (s : Setup) where
  forget : s.C.Obj → K.Hom layers layers
  forget_one : forget s.C.one = K.ident layers
  forget_mul : ∀ x y, forget (s.C.mul x y) = K.comp (forget x) (forget y)
  identify : forget s.m = w.M
  detect : ∀ x, forget x ≠ K.nil → ∃ d, Nonzero (s.h.H x d)
  trace_rule : ∀ x, K.invisible (forget x) → ∀ d, IsZero (s.tr.H x d)

variable {K : Calculus.{u}} {w : Witness K} {s : Setup}

theorem Interpretation.power_eq (I : Interpretation w s) (n : Nat) :
    I.forget (s.C.pow s.m n) = K.pow w.M n := by
  induction n with
  | zero => exact I.forget_one
  | succ n ih => rw [Tensor.pow_succ, I.forget_mul, I.identify, ih, Calculus.pow]

theorem Interpretation.powers (I : Interpretation w s) : Powers s.C s.h s.tr s.m where
  detected n _ := I.detect _ (by rw [I.power_eq]; exact w.powers_live n)
  traceless n hn := by
    apply I.trace_rule
    rw [I.power_eq]
    cases n with
    | zero => exact False.elim ((Nat.lt_irrefl 0) hn)
    | succ n => exact w.powers_invisible n

/-- The conditional conclusion in terms of the underlying graded groups.
Neither unbounded Tor nor vanishing of the positive HH of A is an input. -/
theorem reduceHan (I : Interpretation w s) :
    Unbounded s.tor ∧ VanishesAboveZero s.hh :=
  recurrenceOfPowers s I.powers

theorem noUniformTorBound (I : Interpretation w s) :
    ¬ ∃ b : Nat, ∀ d : Nat, b < d → IsZero (s.tor d) :=
  noFiniteBound ⟨s, I.powers⟩

end Han
