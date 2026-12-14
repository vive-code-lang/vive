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

def input (q : Read.Query) : Frame := q.fresh #[ref,reg .key] .vacant
def out (q : Read.Query) (hit : Bool) : Frame :=
  let present := if hit then 1 else 0
  match q with
  | .find f => response f #[ref,reg .key] hit (.word (.ref .pos))
  | .contains (some f) => response f #[ref,reg .key] true (.word (.lit present))
  | .contains none => #[ref,reg .key,.word (.lit present)]

theorem arguments (q : Read.Query) (r : Request) (i u : Nat) (saved : Slots) :
    ({slots r i with units:=u, saved:=saved} : Env Mark Unit).structured.slots (input q) = Read.inputs q r := by
  rcases q with f | (_ | f) <;> simp only [input,Read.inputs,Read.Query.fresh,argsEval] <;> rfl

theorem answer (goal : Read.Query) (r : Request) (h : r.vec.found r.key = hit) (u : Nat) (saved : Slots) :
    ({slots r (r.vec.position r.key) with units:=u, saved:=saved} : Env Mark Unit).structured.slots
      (out goal hit) = goal.output r := by
  rcases goal with f | (_ | f) <;> simp only [out,Read.Query.output,h,replyEval] <;> rfl

def Layout.state (l : Layout) (i : Number Mark) : Frame :=
  let base := ((Template.privateSlots l.size).set! 0 ref).set! 1 (reg .key)
  (base.set! l.length (reg .len)).set! l.index (.word i)

def Layout.inst (l : Layout) (r : Request) (i : UInt64) (saved : Slots) : Slots :=
  let base := ((savedSlots l.size saved).set! 0 (some r.vec.view)).set! 1 (word r.key)
  (base.set! l.length (word r.vec.len.toUInt64)).set! l.index (word i)

theorem Layout.interpret (l : Layout) (x : Sample phase) (n : Number Mark) (saved : Slots) :
    ((env x).withSaved saved).slots (l.state n) = l.inst x.r ((env x).number n) saved := by
  simp only [state,inst,Env.put,Env.privateSlots]
  cases n <;> rfl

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
    if let .step (.cmp .lt (.reg j) (.reg n)) .. := q.code[i]! then
      let l := Layout.mk ((input f).size+q.decl.locals.length) i j n
      if let some paths := paths? p q f l then return ⟨l,paths⟩
  none

end Find

end Vive.Core.Reference.Library.WordVector
