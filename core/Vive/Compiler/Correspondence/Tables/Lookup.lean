-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tables.Source
import Vive.Compiler.Correspondence.Iteration.Lookup

/-! Relate a lexical lookup to the actual worker at all word indices.
    The first step selects an element and the second returns. On a
    miss the in-place argument still contains the caller's index. -/

namespace Vive.Compiler.Correspondence.Tables
open Core Reference Reference.Machine

def argument (i : UInt64) : Slots := #[some (.word i)]

def outcome (i : UInt64) (v : Option UInt64) : Stop :=
  .returned v.isSome (argument (v.getD i))

def signature (q : CheckedProc) : Prop :=
  q.decl.locals.isEmpty ∧ q.decl.args.map (fun x => (x.ty,x.live)) = [(.word,true)]

instance : Decidable (signature q) := by unfold signature; infer_instance

structure Certificate (d : Vive.Source.Declaration) (q : CheckedProc) where
  lookup : TableScans.Lookup q
  frame : signature q
  table : image d = .ok lookup.table

def check (d : Definition names modules) (q : CheckedProc) : Result (Certificate d.raw q) := do
  let some a := TableScans.lookup? q | throw "expected a literal lookup with two immediate returns"
  let ⟨table,decoded⟩ ← d.table.get
  if agrees : signature q ∧ table = a.table then
    return ⟨a,agrees.1,agrees.2 ▸ decoded⟩
  else throw "literal layout or contents differ from the source declaration"

theorem Certificate.read (c : Certificate d q) (i : UInt64) :
    value d i = .ok c.lookup.table.words[i.toNat]? := by simp [value,c.table,Except.map]

private theorem init (h : signature q) : entrySlots q (argument i) = argument i := by
  have nil := List.isEmpty_iff.mp h.1
  simp [entrySlots,nil]

private theorem input : readArg (argument i) (.reg 0) = .ok i := by rfl

private theorem replace : (argument i).set! 0 (some (.word v)) = argument v := by rfl

theorem Certificate.exec (c : Certificate d q) (i : UInt64) :
    Machine.exec graph policy (fuel+2) (Machine.frame q (argument i)) [] m =
      (value d i).map (fun v => (outcome i v,m)) := by
  cases found : c.lookup.table.words[i.toNat]? <;>
    simp [Machine.exec,advance,Machine.frame,init c.frame,c.lookup.load,runOp,input,found,
      c.lookup.hit,c.lookup.miss,bind,pure,Except.bind,Except.pure,c.read,outcome,Except.map,replace] <;>
    rfl

/-- The precise fuel, return status, frame and memory of a lookup.
    The result on the right is obtained by decoding source tokens. -/
theorem Certificate.exec_iff (c : Certificate d q) :
    Machine.exec graph policy fuel (Machine.frame q (argument i)) [] m = .ok (result,final) ↔
      2 ≤ fuel ∧ (value d i).map (outcome i) = .ok result ∧ final = m := by
  cases fuel with
  | zero => simp [Machine.exec,throw]
  | succ fuel =>
    cases fuel with
    | zero =>
      cases found : c.lookup.table.words[i.toNat]? <;>
        simp [Machine.exec,advance,Machine.frame,init c.frame,c.lookup.load,runOp,input,found,
          bind,pure,Except.bind,Except.pure,throw]
    | succ rest => simp [c.exec i,c.read i,Except.map,eq_comm]

theorem Certificate.runs_iff (c : Certificate d q) :
    (∃ fuel, Machine.exec graph policy fuel (Machine.frame q (argument i)) [] m = .ok (result,final)) ↔
      (value d i).map (outcome i) = .ok result ∧ final = m := by
  constructor
  · rintro ⟨_,run⟩
    exact (c.exec_iff.mp run).2
  · intro item
    exact ⟨2,c.exec_iff.mpr ⟨Nat.le_refl 2,item⟩⟩

theorem Certificate.called (c : Certificate d q) (target : graph.findProc? name = some q)
    (read : readArg s (.reg slot) = .ok i) (fits : slot < s.size)
    (ran : Frame.Order.Performs graph dec policy s (.call name [] [slot] []) sample ok t) :
    ∃ v, value d i = .ok v ∧ ok = v.isSome ∧ readArg t (.reg slot) = .ok (v.getD i) := by
  exact ⟨_,c.read i,Iteration.Table.call ⟨q,target,c.lookup⟩ read fits ran⟩

end Vive.Compiler.Correspondence.Tables
