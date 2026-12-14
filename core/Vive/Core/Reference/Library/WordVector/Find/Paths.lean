-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Find.Reader

/-! Locate the loop by its unsigned index/length test. Its invariant
    fixes the input view, key, live length and index. Other private
    slots can carry any value or vacancy through the backedge. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Find
open Adapter

structure Layout where
  size : Nat
  pc : Nat
  index : Nat
  length : Nat

def input : Frame := #[ref,reg .key,.vacant,.vacant]
def out (hit : Bool) : Frame :=
  #[ref,reg .key,.word (.lit (if hit then 0 else 1)),if hit then reg .pos else .word (.lit 0)]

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

structure Paths (p : Checked) (q : CheckedProc) (l : Layout) where
  enter : Landing (env (s := .setup)) p q (entry env q input) 0 l.pc (l.state (.lit 0)) 0
  next : Landing (env (s := .prior)) p q (l.siteAt q .prior) 0 l.pc (l.state (.ref .next)) 0
  hit : Completion (env (s := .hit)) p (l.siteAt q .hit) 0 true (out true) 0
  miss : Completion (env (s := .end_)) p (l.siteAt q .end_) 0 true (out false) 0

private def paths? (p : Checked) (proc : CheckedProc) (l : Layout) : Option (Paths p proc l) := do
  let head := l.state (.ref .pos)
  let e ← (reader p .setup).prelude? proc l.pc input
  let n ← (reader p .prior).segment? proc l.pc l.pc head (again := true)
  let h ← (reader p .hit).from? proc l.pc head 0
  let m ← (reader p .end_).from? proc l.pc head 0
  return ⟨← e.land? (l.state (.lit 0)),← n.land? (l.state (.ref .next)),← h.finish? true (out true),
    ← m.finish? true (out false)⟩

structure Certificate (p : Checked) (q : CheckedProc) where
  layout : Layout
  paths : Paths p q layout

def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  for i in [:q.code.size] do
    if let .step (.cmp .lt (.reg j) (.reg n)) .. := q.code[i]! then
      let l := Layout.mk (4+q.decl.locals.length) i j n
      if let some paths := paths? p q l then return ⟨l,paths⟩
  none

end Find

end Vive.Core.Reference.Library.WordVector
