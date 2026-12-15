-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Find.Reader

/-! Locate the loop by its unsigned index/length test. Its invariant
    fixes the input view, key, live length and index. Other private
    slots can carry any value or vacancy through the backedge. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Find
open Adapter Collection.Dense.Edit

structure Layout where
  size : Nat
  pc : Nat
  index : Nat
  length : Nat
  query : Read.Query

private def receiver (q : Read.Query) : Symbol Mark (Payload Mark Unit) :=
  .object (q.handle (.atom ()) (fun v => .tuple [v]) .ref)

def input (q : Read.Query) : Frame := q.fresh #[receiver q,reg .key] .vacant
def out (q : Read.Query) (hit : Bool) : Frame :=
  let present := if hit then 1 else 0
  match q with
  | .find f => response f #[ref,reg .key] hit (.word (.ref .pos))
  | .contains (some f) => response f #[ref,reg .key] true (.word (.lit present))
  | .contains none => #[ref,reg .key,.word (.lit present)]
  | .search _ => #[receiver q,reg .key,.object (.tuple
      (if hit then [.word (.lit 0),.word (.ref .pos)] else [.word (.lit 1)]))]
  | .member _ => response .result #[receiver q,reg .key] true (.word (.lit present))

theorem arguments (q : Read.Query) (r : Request) (i u : Nat) (saved : Slots) :
    ({slots r i with units:=u, saved:=saved} : Env Mark Unit).structured.slots (input q) = Read.inputs q r := by
  rcases q with f | (_ | f) | (_ | _) | (_ | _) <;> simp only [input,Read.inputs,Read.Query.fresh,argsEval] <;> rfl

theorem answer (goal : Read.Query) (r : Request) (h : r.vec.found r.key = hit) (u : Nat) (saved : Slots) :
    ({slots r (r.vec.position r.key) with units:=u, saved:=saved} : Env Mark Unit).structured.slots
      (out goal hit) = goal.output r := by
  rcases goal with f | (_ | f) | (_ | _) | (_ | _) <;> simp only [out,Read.Query.output,h,replyEval] <;> first | rfl | cases hit <;> rfl

def Layout.state (l : Layout) (i : Number Mark) : Frame :=
  let base := ((Template.privateSlots l.size).set! 0 (receiver l.query)).set! 1 (reg .key)
  (base.set! l.length (reg .len)).set! l.index (.word i)

def Layout.inst (l : Layout) (r : Request) (i : UInt64) (saved : Slots) : Slots :=
  let base := ((savedSlots l.size saved).set! 0 (some (Read.receiver l.query r))).set! 1 (word r.key)
  (base.set! l.length (word r.vec.len.toUInt64)).set! l.index (word i)

theorem Layout.interpret (l : Layout) (x : Sample phase) (n : Number Mark) (saved : Slots) :
    ((env x).withSaved saved).slots (l.state n) = l.inst x.r ((env x).number n) saved := by
  simp only [state,inst,Env.put,Env.privateSlots]
  cases n <;> rcases l.query with _ | _ | (_ | _) | (_ | _) <;> rfl

theorem Layout.current (l : Layout) (x : Sample phase) :
    (env x).slots (l.state (.ref .pos)) = l.inst x.r x.i.toUInt64 x.saved := l.interpret x (.ref .pos) x.saved

def Layout.siteAt (l : Layout) (proc : CheckedProc) (phase : Phase) :=
  site (env (s := phase)) proc l.pc (l.state (.ref .pos))

structure Paths (p : Checked) (q : CheckedProc) (f : Read.Query) (l : Layout) where
  enter : Landing (env (s := .setup)) p q (entry env q (input f)) 0 l.pc (l.state (.lit 0)) 0
  next : Landing (env (s := .prior)) p q (l.siteAt q .prior) 0 l.pc (l.state (.ref .next)) 0
  hit : Completion (env (s := .hit)) p (l.siteAt q .hit) 0 true (out f true) 0
  miss : Completion (env (s := .end_)) p (l.siteAt q .end_) 0 true (out f false) 0

private def paths? (p : Checked) (proc : CheckedProc) (f : Read.Query) (l : Layout) : Option (Paths p proc f l) := do
  let head := l.state (.ref .pos)
  let e ← (reader p .setup).prelude? proc l.pc (input f)
  let n ← (reader p .prior).segment? proc l.pc l.pc head (again := true)
  let h ← (reader p .hit).from? proc l.pc head 0
  let m ← (reader p .end_).from? proc l.pc head 0
  return ⟨← e.land? (l.state (.lit 0)),← n.land? (l.state (.ref .next)),← h.finish? true (out f true),
    ← m.finish? true (out f false)⟩

structure Certificate (p : Checked) (q : CheckedProc) (f : Read.Query) where
  layout : Layout
  paths : Paths p q f layout

def certify? (p : Checked) (q : CheckedProc) (f : Read.Query) : Option (Certificate p q f) := do
  for i in [:q.code.size] do
    match q.code[i]! with
    | .step (.cmp .lt (.reg j) (.reg n)) ..
    | .step (.scalar _ (.integer ⟨.lt,_,_⟩ (.reg j) (.reg n))) .. =>
      let l := Layout.mk ((input f).size+q.decl.locals.length) i j n f
      if let some paths := paths? p q f l then return ⟨l,paths⟩
    | _ => pure ()
  none

end Find

end Vive.Core.Reference.Library.WordVector
