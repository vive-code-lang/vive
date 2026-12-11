-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Framed.Captured

/-! Observe a logical return at operand evaluation and publication.
    One set of reference visits witnesses the value and order of
    every position in the tuple. -/
namespace Vive.Compiler.Correspondence.Framed.Returned
open Core Core.Reference
open Frame.Order (Projected Visit)
open Capture (resolve named Recorded)
variable {ok : Bool} {es : List Surface.Expr}

private def endAt (r : Returned ok es) (s : Frame.Script) (pc : String → Result Nat) : Result Nat := do
  let last ← pc r.last
  return if ok then last + s.frame.stagedResults.length else last

def returnPC (r : Returned ok es) (s : Frame.Script) := r.endAt s (Capture.lookup s)

/-- Start with every evaluation, in order, then every publication. -/
def phases (r : Returned ok es) : List (ReturnedPlace × Bool) :=
  r.values.map (·,false) ++ r.values.map (·,true)

private theorem present {r : Returned ok es} {a} (h : a ∈ r.phases) : a.1 ∈ r.values := by
  rcases List.mem_append.mp h with h|h <;> obtain ⟨_,mem,rfl⟩ := List.mem_map.mp h <;> exact mem

private def phaseAt (pc : String → Result Nat) (a : ReturnedPlace × Bool) :=
  (pc (if a.2 then a.1.commitAt else a.1.readAt)).toOption.getD 0

def position (s : Frame.Script) := phaseAt (Capture.lookup s)

private theorem position_eq {s : Frame.Script} {a : ReturnedPlace × Bool} (got : resolve s a.1 = .ok c) :
    position s a = c.time a.2 := by
  obtain ⟨_,rd,wr⟩ := Capture.resolve_source got
  cases e : a.2 <;> simp [position,phaseAt,Capture.time,e,rd,wr,Except.toOption]

abbrev Ordered (r : Returned ok es) (s : Frame.Script) := r.phases.Pairwise (fun a b => position s a ≤ position s b)

private def follows (pos : α → Nat) (lo : Nat) : List α → Bool
  | [] => true
  | x :: xs =>
    let here := pos x
    lo ≤ here && follows pos here xs

private theorem follows_iff (pos : α → Nat) (lo : Nat) (xs : List α) :
    follows pos lo xs ↔ (∀ x ∈ xs, lo ≤ pos x) ∧ xs.Pairwise (fun a b => pos a ≤ pos b) := by
  induction xs generalizing lo with
  | nil => simp [follows]
  | cons x xs ih =>
    simp only [follows,Bool.and_eq_true,decide_eq_true_eq,ih,List.forall_mem_cons,List.pairwise_cons]
    exact ⟨fun ⟨le,rest,h⟩ => ⟨⟨le,fun y mem => Nat.le_trans le (rest y mem)⟩,rest,h⟩,
      fun ⟨⟨le,_⟩,rest,h⟩ => ⟨le,rest,h⟩⟩

def Verified (r : Returned ok es) (p : Frame.Order.Program) (q : CheckedProc) : Prop :=
  ∃ last, r.returnPC p.script = .ok last ∧ p.read last = some (.ret ok) ∧ r.Ordered p.script ∧
    ∀ x ∈ r.values, Capture.Checked p q ok last x

def verify (r : Returned ok es) (p : Frame.Order.Program) (q : CheckedProc) (checks : Capture.Checks p q) :
    Result (PLift (r.Verified p q)) := do
  match h : r.endAt p.script checks.pc.val with
  | .error reason => throw reason
  | .ok last =>
    if ret : p.read last = some (.ret ok) then
      if order : follows (phaseAt checks.pc.val) 0 r.phases then
        let verified ← Certification.all (Capture.certify p q ok last · checks) r.values
        return ⟨by
          rw [checks.pc.property] at h order
          exact ⟨last,h,ret,((follows_iff _ _ _).mp order).2,verified.down⟩⟩
      else throw "tuple operands or publications are out of order"
    else throw "expected the declared outcome after publication"

def Output (r : Returned ok es) (p : Frame.Order.Program) (q : CheckedProc) (policy : RunPolicy)
    (initial out : Slots) (log : List Frame.Order.Event) (seen : Nat → Visit) (i : Nat) (e : Surface.Expr) : Prop :=
  ∃ x c, r.values[i]? = some x ∧ (exitNames r.exits ok)[i]? = some x.destination ∧
    resolve p.script x = .ok c ∧ named q ok x.destination c.destination ∧
    (∀ key, r.scope.origin e x.destination = some key → Capture.operand p.script key = .ok c.value) ∧
    ∀ commit, Recorded p q policy initial out log seen c commit

def Timeline (r : Returned ok es) (p : Frame.Order.Program) (q : CheckedProc)
    (policy : RunPolicy) (initial out : Slots) (events : List Frame.Order.Event) : Prop :=
  ∃ seen : Nat → Visit, r.phases.Pairwise (fun a b => (seen (position p.script a)).events <+: (seen (position p.script b)).events) ∧
    ∀ (i : Nat) e, es[i]? = some e → r.Output p q policy initial out events seen i e

/-- Each declared destination has the value of its original operand.
    The evaluation and publication prefixes belong to one ordered
    sequence, including the public moves of staged results. -/
theorem Verified.timeline {r : Returned ok es} {initial : Slots}
    (proof : r.Verified p q) (size : initial.size = q.decl.slots.length) (target : r.returnPC p.script = .ok pc)
    (history : Projected p q policy initial pc out events) : r.Timeline p q policy initial out events := by
  obtain ⟨last,h,_,order,items⟩ := proof
  cases Except.ok.inj (h.symm.trans target)
  obtain ⟨seen,visit⟩ := history.points
  rw [size] at visit
  refine ⟨seen,?_,?_⟩
  · apply List.Pairwise.imp_of_mem _ order
    intro a b ha hb le
    obtain ⟨x,ax,_,av⟩ := items _ (present ha)
    obtain ⟨y,by_,_,bv⟩ := items _ (present hb)
    rw [position_eq ax,position_eq by_] at le ⊢
    exact av.ordered bv visit le
  · intro i e source
    have bound := (List.getElem?_eq_some_iff.mp source).1
    have found : i < r.values.length := r.arity ▸ bound
    let x := r.values[i]
    have key : r.values[i]? = some x := List.getElem?_eq_getElem found
    obtain ⟨c,resolve_,named_,ver⟩ := items x (List.mem_of_getElem? key)
    refine ⟨x,c,key,?_,resolve_,named_,?_,ver.record visit⟩
    · rw [←r.names,List.getElem?_map,key]
      rfl
    · intro input operand
      rw [←r.operand source key operand]
      exact (Capture.resolve_source resolve_).1

end Vive.Compiler.Correspondence.Framed.Returned
