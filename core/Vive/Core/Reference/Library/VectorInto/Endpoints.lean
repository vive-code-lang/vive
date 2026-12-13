-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Core.Reference.Library.VectorInto.Model

/-! The constructor, both consuming endpoints and the length query
executed in the selected physical Core body. -/
namespace Vive.Core.Reference.Library.VectorInto
open Machine

def startCode : List Instr :=
  [.step (.compactOpen 2 0 (.lit 0)) 1 1,.step (.pack 1 [2]) 2 2,.ret true]

abbrev Begins (q : CheckedProc) := Body q startCode 1

def opened (cap : Nat) (c : Cursor) (out : Option Value := none) : Slots :=
  #[none,out,some (.compact cap c)]

def packed (cap : Nat) (c : Cursor) (out : Option Value := none) : Slots :=
  #[some (iterator cap c),out,none]

theorem unpack : runOp policy (packed cap c) m (.unpack 0 [2]) = .ok ⟨true,opened cap c,m⟩ := rfl

theorem wrap : runOp policy (opened cap c out) m (.pack 0 [2]) = .ok ⟨true,packed cap c out,m⟩ := rfl

theorem Begins.executes (h : Begins q) (r : Start) : (begin_ r).runs p q 3 := by
  let s : Slots := #[some (.buffer r.cap r.value),none,none]
  let c := Core.Compaction.start r.value
  let t := #[none,some (iterator r.cap c),none]
  have src := compactOpen_at r.policy s r.mem 0 2 r.cap r.value (.lit 0) 0 rfl rfl
  simp only [UInt64.reduceToNat,Nat.zero_le,↓reduceIte,Core.Compaction.startAt_zero] at src
  have save : runOp r.policy (opened r.cap c) r.mem (.pack 1 [2]) = .ok ⟨true,t,r.mem⟩ := rfl
  dsimp only [Adapter.Call.runs,begin_]
  rw [frame,entry_vacant_locals h.vacant]
  exact ⟨t,(step (h.site 0) src).trans ((step (h.site 1) save).trans (ret (h.site 2))),rfl⟩

def begin? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation begin_ p q) := do
  let cert ← body? q startCode 1
  return ⟨⟨3,0⟩,Begins.executes cert.down⟩

namespace Query

private def op (back : Bool) : Op := if back then .compactNextBack 2 1 else .compactNext 2 1

def code : Query → List Instr
  | .length =>
    [.step (.borrow 2 0 ⟨true,[0]⟩) 1 1,.step (.len 1 2) 2 2,.step (.drop 2) 3 3,.ret true]
  | .pop back =>
    [.step (.unpack 0 [2]) 1 1,.step (op back) 2 4,.step (.pack 0 [2]) 3 3,.ret true,
     .step (.pack 0 [2]) 5 5,.ret false]

abbrev Certificate (k : Query) (q : CheckedProc) := Body q k.code 1

private theorem read (back : Bool) (c : Cursor) :
    let v := visit back c
    runOp policy (opened cap c) m (op back) = .ok ⟨v.2.isSome,opened cap v.1 v.2,m⟩ := by
  have view : readCompact (opened cap c) 2 = .ok (cap,c) := rfl
  cases back <;> simp only [op,visit,VectorInto.pop,runOp,view,bind,Except.bind,Bool.false_eq_true,↓reduceIte]
  · cases c.next <;> rfl
  · cases c.nextBack <;> rfl

theorem Certificate.executes (h : Certificate k q) (r : Request) : (k.call r).runs p q 4 := by
  cases k with
  | length =>
    let v := some (Value.reference (iterator r.cap r.value))
    let c := some (Value.reference (.compact r.cap r.value))
    let n := word r.value.pending.size.toUInt64
    have loan : runOp r.policy #[v,none,none] r.mem (.borrow 2 0 ⟨true,[0]⟩) = .ok ⟨true,#[v,none,c],r.mem⟩ := rfl
    have len : runOp r.policy #[v,none,c] r.mem (.len 1 2) = .ok ⟨true,#[v,n,c],r.mem⟩ := rfl
    have end_ : runOp r.policy #[v,n,c] r.mem (.drop 2) = .ok ⟨true,#[v,n,none],r.mem⟩ := by
      have live : liveAt #[v,n,c] 2 = .ok (.reference (.compact r.cap r.value)) := rfl
      simp only [runOp,live,Reference.release,bind,pure,Except.bind,Except.pure]
      rfl
    dsimp only [call,Adapter.Call.runs]
    rw [frame,entry_vacant_locals h.vacant]
    exact ⟨_,(step (h.site 0) loan).trans ((step (h.site 1) len).trans ((step (h.site 2) end_).trans (ret (h.site 3)))),rfl⟩
  | pop back =>
    let v := visit back r.value
    dsimp only [call,Adapter.Call.runs]
    rw [frame,entry_vacant_locals h.vacant]
    refine ⟨packed r.cap v.1 v.2,(step (h.site 0) unpack).trans ((step (h.site 1) (read back r.value)).trans ?_),rfl⟩
    cases (visit back r.value).2.isSome
    · exact (step (h.site 4) wrap).trans (ret (h.site 5))
    · exact (step (h.site 2) wrap).trans (ret (h.site 3))

def certify? [DecidableEq Instr] (k : Query) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation k.call p q) := do
  let cert ← body? q k.code 1
  return ⟨⟨4,0⟩,by cases k <;> exact Certificate.executes cert.down⟩

end Query
end Vive.Core.Reference.Library.VectorInto
