-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Normal
import Vive.Compiler.Correspondence.Lexical.Scalar

/-! Collect the ordinary call names relevant to an expression. Every
    possible reply to a computation can be followed under the same
    call condition, including replies from successive task launches. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
def names : Request → List String
  | .procedure key _ => [key]
  | _ => []

def Covered (ok : String → Prop) (xs : List String) := ∀ x ∈ xs, ok x

@[simp] theorem Covered.nil : Covered ok [] := by simp [Covered]
@[simp] theorem Covered.append : Covered ok (a ++ b) ↔ Covered ok a ∧ Covered ok b := by simp [Covered,or_imp,forall_and]

def Knows (ok : String → Prop) : Computation α → Prop
  | .done _ | .early _ => True
  | .ask n _ next => Covered ok (names n) ∧ ∀ v, Knows ok (next v)

def Enters (send : Dispatch ι ω) (env : ι) (ok : String → Prop) :=
  ∀ {req}, Covered ok (names req) → ∀ {args s c z}, send env req args s c z → Ends send (fun _ => True) c

namespace Knows

theorem done : Knows ok (.done v) := True.intro
theorem early : Knows ok (.early ws : Computation α) := True.intro

theorem bind (lhs : Knows ok a) (rhs : ∀ x, Knows ok (f x)) : Knows ok (a.bind f) := by
  induction a with
  | done x => exact rhs x
  | early => exact early
  | ask _ _ _ ih => exact ⟨lhs.1,fun v => ih v (lhs.2 v)⟩

theorem thenSome (lhs : Knows ok a) (rhs : ∀ x, Knows ok (f x)) : Knows ok (a.thenSome f) :=
  lhs.bind (by intro v; cases v <;> first | exact done | apply rhs)

theorem asWord (h : Knows ok a) : Knows ok a.asWord := h.bind (fun _ => done)

theorem handle (h : Knows ok a) : Knows ok (a.handle f g) := by
  induction a with
  | done | early => exact done
  | ask _ _ _ ih => exact ⟨h.1,fun v => ih v (h.2 v)⟩

theorem queue {r c : Task.Work} (lhs : Knows ok (r ())) (rhs : Knows ok (c ())) : Knows ok (Task.queue g n r c) := by
  refine ⟨Covered.nil,fun v => ?_⟩
  cases v
  · exact done
  · exact lhs.bind (fun _ => rhs.bind (fun _ => done))

theorem propagate (p : Propagation) (ws : Packet) : Knows ok (p.apply ws) := by
  cases ws with
  | nil => exact done
  | cons tag xs =>
    simp only [Propagation.apply]
    split <;> first | exact done | split <;> first | exact early | exact done

theorem ends (h : Knows ok a) (child : Enters send env ok) :
    Ends send (fun x => ∃ log, a.Run log x) (Code.compute env a) := by
  induction a with
  | done => exact .done ⟨[],.done⟩
  | early => exact .blocked
  | ask n xs k ih =>
    refine .request (fun step => child h.1 step) (fun v => ?_)
    exact (ih v (h.2 v)).weaken fun _ ⟨_,run⟩ => ⟨_,.ask run⟩

end Knows

end Termination

end Vive.Compiler.Correspondence.Lexical
