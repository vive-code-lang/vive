-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Replies
import Vive.Compiler.Correspondence.Marked.Bounds

/-!
# Bounded word results of an opaque call

A selected local worker may choose its result from literal words
after a sequence of acquiring calls and cleanup. Check each edge
entering a successful return for the literal assignment. Its range
is available in the caller, including when the result supplies the
endpoint of a nested count.
-/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

structure WordReturn where
  slot : Nat
  top : UInt64

namespace WordReturn
variable {policy : RunPolicy} {w : WordReturn} {pc : Nat} {q : CheckedProc}

def Bounded (w : WordReturn) (s : Slots) := ∃ v, s[w.slot]! = some (.word v) ∧ v ≤ w.top

private def writes (w : WordReturn) : Op → Prop
  | .set i (.lit v) => i = w.slot ∧ v ≤ w.top
  | _ => False

private instance : Decidable (writes w op) := by unfold writes; split <;> infer_instance

private def ends (q : CheckedProc) (i : Nat) : Bool := q.code[i]? matches some (.ret true)

private def last (q : CheckedProc) (w : WordReturn) : Instr → Prop
  | .step op y n => ends q y || ends q n → writes w op
  | .jump i => ends q i = false
  | _ => True

private instance : Decidable (last q w ins) := by unfold last; split <;> infer_instance

def CheckedAt (w : WordReturn) (q : CheckedProc) := ends q 0 = false ∧ q.code.all fun i => decide (last q w i)
instance : Decidable (CheckedAt w q) := by unfold CheckedAt; infer_instance

private theorem previous (check : CheckedAt w q) (hit : q.code[pc]? = some ins) : last q w ins :=
  of_decide_eq_true (Array.all_eq_true'.mp check.2 _ (Array.mem_of_getElem? hit))

private theorem incoming (check : CheckedAt w q) (hit : q.code[pc]? = some (.step op y n))
    {b : Bool} (end_ : ends q (if b then y else n)) : writes w op := by
  apply previous check hit
  cases b <;> simp_all

private theorem written (valid : writes w op) (fits : w.slot < s.size) (ran : runOp policy s m op = .ok out) :
    Bounded w out.slots := by
  unfold writes at valid
  split at valid <;> try contradiction
  rename_i i v
  obtain ⟨rfl,small⟩ := valid
  cases ran
  refine ⟨v,?_,small⟩
  simp [Array.set!_eq_setIfInBounds,fits,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

private theorem observed (run : Observes prog policy oracle q pc s m h trace point n k) (check : CheckedAt w q)
    (fits : w.slot < s.size) (before : ends q pc → Bounded w s) (success : point = .returned true result) :
    Bounded w result := by
  induction run with
  | ret hit => cases success; exact before (by simp [ends,hit])
  | request | release | text | item => contradiction
  | jump hit _ ih => exact ih check fits (by intro h; rw [previous check hit] at h; contradiction) success
  | op hit raw _ ih =>
    exact ih check (by rwa [run_size raw]) (fun h => written (incoming check hit h) fits raw) success
  | denied hit _ _ ih =>
    exact ih check fits (by intro h; have bad := incoming check hit (b := false) h; contradiction) success
  | call hit _ _ _ _ _ _ ih | native hit _ _ _ _ _ ih =>
    exact ih check (by rwa [restoreArgs_size,moveArgs_size]) (by intro h; have bad := incoming check hit h; contradiction) success

theorem CheckedAt.bounded (valid : CheckedAt w q) (fits : w.slot < args.size)
    (run : History prog policy oracle q 0 (entrySlots q args) m h trace true result n k) : Bounded w result :=
  observed run valid (by simp [entrySlots]; omega) (by intro h; rw [valid.1] at h; contradiction) rfl

private def propose (q : CheckedProc) : Option WordReturn := Id.run do
  let mut result := none
  for ins in q.code do
    let .step (.set i (.lit v)) y _ := ins | continue
    unless ends q y do continue
    if let some prev := result then
      if prev.slot != i then return none
      result := some {prev with top := max prev.top v}
    else result := some (WordReturn.mk i v)
  return result

def find (q : CheckedProc) (arity : Nat) :=
  (propose q).filter fun w => decide (w.slot < arity ∧ CheckedAt w q)

def guard (w : WordReturn) (i : Nat) := Test.mk .le (.reply i w.slot) (.literal w.top)

private theorem fits {env : Tape} (hit : env.calls[i]? = some r) (h : w.Bounded r.returned) :
    (w.guard i).value env = some true := by
  obtain ⟨v,read,limit⟩ := h
  simp [guard,Test.value,Atom.value,Atom.word?,hit,read,IR.Cmp.eval,limit]

end WordReturn

namespace Scope
variable {scope : Scope} {policy : RunPolicy}

def resultLimit (scope : Scope) (name : String) (arity : Nat) : Option WordReturn := do
  let prog ← scope
  let q ← prog.findProc? name
  if q.decl.nativeLeaf.isSome then none else WordReturn.find q arity

def ReplyWithin (scope : Scope) (name : String) (arity : Nat) (bit : Bool) (result : Slots) :=
  ∀ w, scope.resultLimit name arity = some w → bit = true → w.Bounded result

theorem limitLocal (h : scope.Includes prog) (found : Machine.findProc prog name = .ok q) (inner : q.decl.nativeLeaf.isSome = false)
    (run : History prog policy oracle q 0 (entrySlots q args) m host trace ok out n k) :
    scope.ReplyWithin name args.size ok out := by
  intro w hit b
  subst ok
  rcases h with rfl | rfl
  · contradiction
  simp [resultLimit,Provider.resolved found,inner] at hit
  have valid : w.slot < args.size ∧ w.CheckedAt q := by
    unfold WordReturn.find at hit
    cases propose : WordReturn.propose q <;> simp [propose,Option.filter] at hit
    obtain ⟨fits,rfl⟩ := hit
    exact fits
  exact valid.2.bounded valid.1 run

theorem limitNative (h : scope.Includes prog) (found : Machine.findProc prog name = .ok q)
    (native : q.decl.nativeLeaf = some leaf) : scope.ReplyWithin name arity ok out := by
  rcases h with rfl | rfl <;> simp [ReplyWithin,resultLimit,Provider.resolved found,native]

def informed (scope : Scope) (name : String) (arity i : Nat) (bit : Bool) (facts : Facts) : Facts :=
  if bit then match scope.resultLimit name arity with
  | none => facts
  | some w => (w.guard i,true) :: facts
  else facts

theorem replyFacts {env : Tape} (prior : Holds env facts) (reply : env.calls[i]? = some r)
    (range : ReplyWithin scope name arity r.ok r.returned) : Holds env (scope.informed name arity i r.ok facts) := by
  unfold informed
  split <;> try assumption
  rename_i success
  split <;> try assumption
  rename_i w found
  exact prior.add (w.fits reply (range w found success))

end Scope

end Vive.Compiler.Correspondence.Marked
