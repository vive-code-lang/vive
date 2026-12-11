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

def op : Query → Op
  | .length => .len 1 2
  | .pop false => .compactNext 2 1
  | .pop true => .compactNextBack 2 1

def code (query : Query) : List Instr :=
  [.step (.unpack 0 [2]) 1 1,.step query.op 2 (if query = .length then 2 else 4),
   .step (.pack 0 [2]) 3 3,.ret true] ++ if query = .length then [] else [.step (.pack 0 [2]) 5 5,.ret false]

abbrev Certificate (k : Query) (q : CheckedProc) := Body q k.code 1

theorem read (k : Query) (c : Cursor) :
    runOp policy (opened cap c) m k.op = .ok ⟨(k.reply c).2.isSome,opened cap (k.reply c).1 (k.reply c).2,m⟩ := by
  have view : readCompact (opened cap c) 2 = .ok (cap,c) := rfl
  cases k with
  | length => rfl
  | pop back =>
    cases back <;> simp only [op,reply,visit,VectorInto.pop,runOp,view,bind,Except.bind,Bool.false_eq_true,↓reduceIte]
    · cases c.next <;> rfl
    · cases c.nextBack <;> rfl

variable {k : Query}

private theorem first (h : Certificate k q) : q.code[0]? = some (.step (.unpack 0 [2]) 1 1) := h.site 0
private theorem ask (h : Certificate k q) : q.code[1]? = some (.step k.op 2 (if k = .length then 2 else 4)) := h.site 1

private theorem exit (h : Certificate k q) (r : Request) :
    let answer := k.reply r.value
    let yes := answer.2.isSome
    let at_ := if yes then 2 else if k = .length then 2 else 4
    run p r.policy q r.mem 2 at_ (opened r.cap answer.1 answer.2) =
      .ok (.returned yes (packed r.cap answer.1 answer.2),r.mem) := by
  dsimp only
  cases ok : (k.reply r.value).2.isSome
  · cases k <;> try contradiction
    exact (step (h.site 4) wrap).trans (ret (h.site 5))
  · exact (step (h.site 2) wrap).trans (ret (h.site 3))

theorem Certificate.executes (h : Certificate k q) (r : Request) : (k.call r).runs p q 4 := by
  dsimp only [call,Adapter.Call.runs]
  rw [frame,entry_vacant_locals h.vacant]
  let result := k.reply r.value
  refine ⟨packed r.cap result.1 result.2,?_,rfl⟩
  exact (step (first h) unpack).trans ((step (ask h) (read k r.value)).trans (exit h r))

def certify? [DecidableEq Instr] (k : Query) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation k.call p q) := do
  let cert ← body? q k.code 1
  return ⟨⟨4,0⟩,Certificate.executes cert.down⟩

end Query
end Vive.Core.Reference.Library.VectorInto
