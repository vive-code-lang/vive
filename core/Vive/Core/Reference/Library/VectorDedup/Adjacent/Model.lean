-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Recovery

/-! Ordinary finite callback histories. The returned values include edits on
    either exit. Settlement owns its argument even when it refuses. -/
namespace Vive.Core.Reference.Library.VectorDedup.Adjacent
open Machine

structure Context where
  policy : Value
  settlement : Value
  memory : Memory

structure Pair where
  state : Context
  later : Value
  earlier : Value

def Pair.args (d : Pair) (same : Option UInt64 := none) : Slots :=
  #[some d.state.policy,some d.state.settlement,some d.later,some d.earlier,same.map Value.word]

structure Disposal where
  settlement : Value
  memory : Memory

def Context.update (s : Context) (d : Disposal) : Context :=
  ⟨s.policy,d.settlement,d.memory⟩

/-- An infallible call can have a single successor in the installed graph. -/
def edge (fallible : Bool) (yes no : Nat) := if fallible then no else yes

def routed (q : CheckedProc) (pc : Nat) : Bool :=
  match q.code[pc]? with
  | some (.step _ yes no) => yes != no
  | _ => false

theorem resumeEdge (allow : ok = false → fallible = true)
    (tail_ : Returns p policy fuel ⟨q,if ok then yes else no,s⟩ m tag result_ after) :
    Returns p policy fuel ⟨q,if ok then yes else edge fallible yes no,s⟩ m tag result_ after := by
  cases ok
  · rw [allow rfl]
    exact tail_
  · exact tail_

abbrev Selected (p : Checked) := Worker p (fun _ => Unit)

structure Handlers (p : Checked) where
  compare : Selected p
  dispose : Selected p

def Handlers.compared (h : Handlers p) (policy : RunPolicy) (before after : Pair)
    (same : Option UInt64) (fuel : Nat) :=
  Returns p policy fuel (frame h.compare.proc before.args) before.state.memory same.isSome
    (after.args same) after.state.memory

def Handlers.disposed (h : Handlers p) (policy : RunPolicy) (d : Pair)
    (ok : Bool) (s : Disposal) (fuel : Nat) :=
  Returns p policy fuel (frame h.dispose.proc #[some d.state.settlement,some d.later])
    d.state.memory ok #[some s.settlement,none] s.memory

/-- Fold the input in order. Only children actually reached require evidence. -/
inductive Walk (h : Handlers p) (policy : RunPolicy) :
    List Value → Context → Bool → List Value → Context → Nat → Prop
  | empty : Walk h policy [] a true [] a 0
  | last : Walk h policy [x] a true [x] a 0
  | rejected (run : h.compared policy ⟨a,y,x⟩ b none n) :
      Walk h policy (x::y::rest) a false (b.earlier::b.later::rest) b.state n
  | distinct (run : h.compared policy ⟨a,y,x⟩ b (some 0) n)
      (next : Walk h policy (b.later::rest) b.state ok ys c k) :
      Walk h policy (x::y::rest) a ok (b.earlier::ys) c (n+k)
  | consumed (run : h.compared policy ⟨a,y,x⟩ b (some w) n) (same : w ≠ 0)
      (settled : h.disposed policy b true d m)
      (next : Walk h policy (b.earlier::rest) (b.state.update d) ok ys c k) :
      Walk h policy (x::y::rest) a ok ys c (n+m+k)
  | interrupted (run : h.compared policy ⟨a,y,x⟩ b (some w) n) (same : w ≠ 0)
      (settled : h.disposed policy b false d m) :
      Walk h policy (x::y::rest) a false (b.earlier::rest) (b.state.update d) (n+m)

def frameSlots (cap : Nat) (xs : List Value) (s : Context) : Slots :=
  #[some (.buffer cap xs.toArray),some s.policy,some s.settlement]

open VectorInto (Cursor)

def code (cmp dispose finish_ : String) : List Instr :=
  [.step (.len 7 0) 1 1, .step (.cmp .lt (.reg 7) (.lit 2)) 2 3, .ret true,
   .step (.compactOpen 3 0 (.lit 0)) 4 4, .step (.compactNext 3 5) 5 26, .jump 8,
   .step (.call finish_ [] [3,0] []) 7 7, .ret false,
   .step (.compactNext 3 4) 9 25, .jump 13,
   .step (.compactKeep 3 5) 11 10, .step (.compactKeep 3 4) 12 11, .jump 6,
   .step (.call cmp [] [1,2,4,5,6] []) 14 10, .step (.cmp .eq (.reg 6) (.lit 0)) 15 18,
   .step (.compactKeep 3 5) 16 15, .step (.move 4 5) 17 17, .jump 23,
   .jump 22, .step (.compactKeep 3 5) 20 19, .step (.drop 6) 21 21, .jump 6,
   .step (.call dispose [] [2,4] []) 23 19, .step (.drop 6) 24 24, .jump 8,
   .step (.compactKeep 3 5) 26 25, .step (.call finish_ [] [3,0] []) 27 7, .ret true]

structure Certificate (p : Checked) (q : CheckedProc) where
  h : Handlers p
  finish_ : FinishWorker p
  body : Body q (code h.compare.name h.dispose.name finish_.name) 5

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let cmp ← Worker.find? p q 13 (fun _ => some ())
  let dispose ← Worker.find? p q 22 (fun _ => some ())
  let finish_ ← Worker.find? p q 26 Compaction.Finish.certify?
  let body ← body? q (code cmp.name dispose.name finish_.name) 5
  return ⟨⟨cmp,dispose⟩,finish_,body.down⟩

structure Layout where
  cap : Nat
  size : UInt64

def Layout.slots (l : Layout) (s : Context) (c : Cursor) (later earlier : Option Value := none)
    (same : Option UInt64 := none) : Slots :=
  #[none,some s.policy,some s.settlement,some (.compact l.cap c),later,earlier,same.map Value.word,word l.size]

def Layout.live (l : Layout) (s : Context) (w : Window) : Slots :=
  l.slots s (w.cursor 1) none (some w.earlier)

def Layout.pair (l : Layout) (kept : Array Value) (gaps : Nat) (rest : List Value)
    (b : Pair) (same : Option UInt64) :=
  l.slots b.state ⟨kept,gaps+2,rest⟩ (some b.later) (some b.earlier) same

theorem Certificate.close (e : Certificate p q) (l : Layout) (s : Context) (c : Cursor) (ok : Bool) :
    Returns p policy (2*c.unread.length+6) ⟨q,if ok then 26 else 6,l.slots s c⟩
      s.memory ok (frameSlots l.cap c.contents s) s.memory := by
  let out : Slots := #[some (.buffer l.cap c.finish),some s.policy,some s.settlement,
    none,none,none,none,word l.size]
  have done_ : Returns p policy 1 ⟨q,if ok then 27 else 7,out⟩ s.memory ok
      (frameSlots l.cap c.contents s) s.memory := by
    cases ok <;> exact ⟨out,ret (e.body.site _),rfl⟩
  have closed := e.finish_.recovers (policy:=policy) (m:=s.memory) l.cap c
  apply Returns.extend (n:=Core.Compaction.Finish.cost c + 1 + 1)
  · cases ok
    · exact e.finish_.call (e.body.site 6) rfl closed (by change 2 ≤ 3; decide) rfl done_
    · exact e.finish_.call (e.body.site 26) rfl closed (by change 2 ≤ 3; decide) rfl done_
  · simp only [Core.Compaction.Finish.cost,Core.Compaction.pending_size]
    split <;> omega

end Vive.Core.Reference.Library.VectorDedup.Adjacent
