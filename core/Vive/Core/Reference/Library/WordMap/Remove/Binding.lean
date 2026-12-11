-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.InstructionStep
import Vive.Core.Reference.Library.WordMap.Remove.Model
import Vive.Core.Reference.Library.WordMap.Home

/-! The two pair-returning bindings have the same public result but
    different provider arguments. Inspect the selected call and its
    actual setup to distinguish a loan of a fresh scalar snapshot
    from a snapshot passed by value. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Remove

namespace Binding
open Machine

def slots (borrowed : Bool) : List Nat := if borrowed then [0,6,7,8] else [0,5,6,7]
def pc (borrowed : Bool) := if borrowed then 3 else 2
def count (borrowed : Bool) := if borrowed then 8 else 7

private def provider (borrowed : Bool) (q : CheckedProc) :=
  q.decl.sourceName = (if borrowed then "map_remove_entry" else "map_take_entry") ∧
  q.decl.args.map (fun s => (s.ty,s.live)) =
    [(.named "HashMap" [.word,.word],true),(if borrowed then .ref .word else .word,true),(.word,false),(.word,false)]

private instance (b q) : Decidable (provider b q) := by unfold provider; infer_instance
private abbrev Verified (b : Bool) (q : CheckedProc) := PLift (provider b q)

/-- Leading selected instructions. The borrowed form drops the loan
    and then its snapshot immediately on either edge. -/
private def code (callee : String) : Bool → List Instr
  | false =>
    [.step (.set 11 (.reg 1)) 1 1,.step (.set 5 (.reg 1)) 2 2,.step (.call callee [] (slots false) []) 3 9]
  | true =>
    [.step (.set 12 (.reg 1)) 1 1,.step (.set 5 (.reg 1)) 2 2,.step (.borrow 6 5 ⟨false,[]⟩) 3 3,
     .step (.call callee [] (slots true) []) 4 7,.step (.drop 6) 5 5,.step (.drop 5) 6 6,.jump 10,
     .step (.drop 6) 8 8,.step (.drop 5) 9 9]

private def begins (q : CheckedProc) (c : List Instr) := q.code.toList.take c.length = c

structure Certificate (p : Checked) (q : CheckedProc) (borrowed : Bool) where
  target : Worker p (Verified borrowed)
  initial : VacantLocals q (count borrowed)
  leading : begins q (code target.name borrowed)

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) (b : Bool) : Option (Certificate p q b) := do
  let check := fun r => if h : provider b r then some (PLift.up h) else none
  let w ← Worker.find? p q (pc b) check
  let c := code w.name b
  if h : VacantLocals q (count b) ∧ q.code.toList.take c.length = c then return ⟨w,h.1,h.2⟩
  none

private theorem site (d : Certificate p q b) (i : Nat) (h : i < (code d.target.name b).length) :
    q.code[i]? = (code d.target.name b)[i]? := by
  simpa [List.getElem?_take,h] using congrArg (fun xs => xs[i]?) d.leading

def input (t : Table) (k : UInt64) := #[some t.owner,word k,none,none,none]
def query (b : Bool) (k : UInt64) := if b then Value.reference (.word k) else .word k
def values (t : Table) (b : Bool) (k : UInt64) := #[some t.owner,some (query b k),none,none]

/-- The exact state at the provider call. Slot 1 remains the caller's
    key. Slot 5 carries its independent snapshot, and only the borrowed
    form lends slot 5 through slot 6. -/
def ready (t : Table) (k : UInt64) (b : Bool) :=
  if b then #[some t.owner,word k,none,none,none,word k,some (.reference (.word k)),none,none,none,none,none,word k]
  else #[some t.owner,word k,none,none,none,word k,none,none,none,none,none,word k]

theorem Certificate.setup (d : Certificate p q b) (t : Table) (k : UInt64) :
    exec p policy (fuel+pc b) (frame q (input t k)) [] m =
      run p policy q m fuel (pc b) (ready t k b) := by
  rw [frame,entry_vacant_locals d.initial]
  cases b
  · let mid := (input t k ++ Array.replicate 7 none).set! 11 (word k)
    calc
      _ = run p policy q m (fuel+1) 1 mid := step (ok := true) (site d 0 (by simp [code])) rfl
      _ = _ := step (ok := true) (site d 1 (by simp [code])) rfl
  · let mid := (input t k ++ Array.replicate 8 none).set! 12 (word k)
    let copy := mid.set! 5 (word k)
    calc
      _ = run p policy q m (fuel+2) 1 mid := step (ok := true) (site d 0 (by simp [code])) rfl
      _ = run p policy q m (fuel+1) 2 copy := step (ok := true) (site d 1 (by simp [code])) rfl
      _ = _ := step (ok := true) (site d 2 (by simp [code])) rfl

def continuation (q : CheckedProc) (t : Table) (k : UInt64) (b : Bool) : Continuation :=
  Frame.save ⟨q,pc b,ready t k b⟩ (slots b) [] (if b then 4 else 3) (if b then 7 else 9)

theorem prepared (t : Table) (k : UInt64) (b : Bool) :
    prepareCall (ready t k b) (slots b) [] = .ok (some (values t b k,[])) := by
  change Except.ok (some (((slots b).map (fun i => (ready t k b)[i]!)).toArray,[])) = _
  cases b <;> simp [slots,ready,values,query]

private theorem saved (q : CheckedProc) (t : Table) (k : UInt64) (b : Bool) :
    let c := continuation q t k b
    c.caller.slots[1]! = word k ∧ (b = true → c.caller.slots[5]! = word k) := by
  cases b <;> simp [continuation,moveArgs,slots,ready,Array.set!_eq_setIfInBounds]

theorem Certificate.call (d : Certificate p q b) : q.code[pc b]? =
    some (.step (.call d.target.name [] (slots b) []) (if b then 4 else 3) (if b then 7 else 9)) := by
  cases b
  · exact site d 2 (by simp [code])
  · exact site d 3 (by simp [code])

theorem Certificate.drops (d : Certificate p q true) (ok : Bool) :
    let i := if ok then 4 else 7
    q.code[i]? = some (.step (.drop 6) (i+1) (i+1)) ∧ q.code[i+1]? = some (.step (.drop 5) (i+2) (i+2)) := by
  cases ok
  · exact ⟨site d 7 (by simp [code]),site d 8 (by simp [code])⟩
  · exact ⟨site d 4 (by simp [code]),site d 5 (by simp [code])⟩

theorem Certificate.passes (d : Certificate p q b) (t : Table) (k : UInt64) :
    let saved := continuation q t k b
    advance p policy ⟨q,pc b,ready t k b⟩ [] m =
      .ok (.next (frame d.target.proc (values t b k)) [saved] m) ∧
    saved.caller.slots[1]! = word k ∧ (b = true → saved.caller.slots[5]! = word k) := by
  refine ⟨?_,saved q t k b⟩
  exact advance_call d.call (prepared t k b) d.target.found d.target.ordinary

end Binding

end Remove

end Vive.Core.Reference.Library.WordMap
