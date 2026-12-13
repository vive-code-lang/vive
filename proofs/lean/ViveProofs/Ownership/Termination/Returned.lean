-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.History
import ViveProofs.Ownership.Termination.Size

/-!
# A supplier return with a smaller receiver

A finite return traces turns within the active frame. The
proof of a decreasing result can therefore use the same
abstract states as a loop rank. Here the comparison applies
at each positive exit of a supplier. Any nested replies are
quantified over during the check.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

open Vive.Compiler.Correspondence.Marked (Observes)

inductive Leaves (g : Checked) (q : CheckedProc) (bit : Bool) (out : Slots) : Nat → Slots → Prop where
  | here (fetch : q.code[pc]? = some (.ret bit)) : Leaves g q bit out pc out
  | step (turn : Turn g q pc s j t) (rest : Leaves g q bit out j t) : Leaves g q bit out pc s

private theorem path (run : Observes g policy oracle q pc s m h ts p n k) (stop : p = .returned bit out) :
    Leaves g q bit out pc s := by
  induction run with
  | item | text | request | release => cases stop
  | ret fetch => cases stop; exact .here fetch
  | jump fetch _ ih => exact .step (.jump fetch) (ih stop)
  | op fetch ran _ ih => exact .step (.op fetch ran) (ih stop)
  | denied fetch pre _ ih => exact .step (.refused fetch pre) (ih stop)
  | call fetch pre found local_ child _ _ ih =>
    exact .step (.reply fetch pre (.worker found local_ (Vive.Compiler.Correspondence.Marked.History.execution child))) (ih stop)
  | native fetch pre found native_ _ _ ih => exact .step (.reply fetch pre (.native found native_)) (ih stop)

theorem leaves (run : Provider.Execution g policy oracle (Machine.frame q args) [] m h (.returned bit out) n k) :
    Leaves g q bit out 0 (entrySlots q args) := by
  obtain ⟨_,trace⟩ := Vive.Compiler.Correspondence.Marked.History.ofExecution run
  exact path trace rfl

def ResultLess (d : Domain g q) (result : Slots → Nat) (i : Nat) (a : d.State) :=
  ∀ {s n out}, d.holds a n s → Leaves g q true out i s → result out < n

def positive (q : CheckedProc) (i : Nat) := q.code[i]?.any (· matches .ret true)

abbrev Cut (d : Domain g q) (result : Slots → Nat) :=
  (i : Nat) → (a : d.State) → Option (PLift (ResultLess d result i a))

theorem ResultLess.next {d : Domain g q} {a : d.State} (exit_ : ¬ positive q i)
    (paths : ∀ p ∈ d.next i a, ResultLess d result p.1 p.2) : ResultLess d result i a := by
  intro _ _ _ seen run
  cases run with
  | here hit => simp [positive,hit] at exit_
  | step turn rest =>
    obtain ⟨b,ok,tail⟩ := d.step seen turn
    exact paths _ ok tail rest

def exitHere (d : Domain g q) : Cut d d.rank := fun pc a => do
  if finish : positive q pc ∧ d.done a then
    return ⟨by
      intro s n out proof run
      cases run with
      | here => exact d.less finish.2 proof
      | step turn _ =>
        have reached := turn.present
        cases ins : (q.code[pc]? : Option Instr) with
        | none => simp [positive,ins] at finish
        | some op => cases op <;> simp_all [positive,edges,Instr.successors,Instr.edges]⟩
  none

def search (d : Domain g q) (cut : Cut d result) : Nat → Cut d result
  | 0 => fun _ _ => none
  | n+1 => fun i a => do
    if let some proof := cut i a then return proof
    if ended : ¬ positive q i then
      let ⟨next⟩ ← collect (fun (p : Nat × d.State) => search d cut n p.1 p.2) (d.next i a)
      return ⟨ResultLess.next ended next⟩
    none

def sameInput (q : CheckedProc) := q.decl.locals.all (·.byteSource.isNone)

theorem initialSlot (ok : sameInput q) (args : Slots) (i : Nat) : (entrySlots q args)[i]! = args[i]! := by
  by_cases h : i < args.size
  · exact entrySlots_value h
  have free := entry_vacant (proc := q) (args := args) (i := i) (by omega) (by
    cases slot : q.decl.locals[i-args.size]? with
    | none => rfl
    | some s => exact List.all_eq_true.mp ok _ (List.mem_of_getElem? slot))
  rw [getElem!_neg args i h]
  simp only [getElem!_def]
  cases hit : (entrySlots q args)[i]? <;> simp [hit] at free
  · rfl
  · exact free

def Reduces (g : Checked) (w : Weight) (q : CheckedProc) (i : Nat) :=
  ∀ args out, Leaves g q true out 0 (entrySlots q args) → w out[i]! < w args[i]!

def reduced (q : CheckedProc) (w : Weight) (slot : Nat) (table : (pc : Nat) → Effects g q (usingSlot w slot) pc) :
    Option (PLift (Reduces g w q slot)) := do
  if ok : sameInput q then
    let d := Effects.domain _ table
    let ⟨proof⟩ ← search d (exitHere d) (q.code.size+1) 0 d.start
    return ⟨by
      intro args out run
      have h := proof (d.init _) run
      change w out[slot]! < w (entrySlots q args)[slot]! at h
      rwa [initialSlot ok] at h⟩
  none

def pop? (g : Checked) (q : CheckedProc) : Option ((i : Nat) × PLift (Reduces g count q i)) := do
  let some (.step (.take i _) ..) := (q.code[0]? : Option Instr) | none
  return ⟨i, ← reduced q count i (takes q i)⟩

end ViveProofs.Ownership.Termination
