-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

inductive Leaves (q : CheckedProc) (bit : Bool) (out : Slots) : Nat → Slots → Prop where
  | here (fetch : q.code[pc]? = some (.ret bit)) : Leaves q bit out pc out
  | step (turn : Turn q pc s j t) (rest : Leaves q bit out j t) : Leaves q bit out pc s

private theorem path (run : Observes g policy oracle q pc s m h ts p n k) (stop : p = .returned bit out) :
    Leaves q bit out pc s := by
  induction run with
  | item | text | request | release => cases stop
  | ret fetch => cases stop; exact .here fetch
  | jump fetch _ ih => exact .step (.jump fetch) (ih stop)
  | op fetch ran _ ih => exact .step (.op fetch ran) (ih stop)
  | denied fetch pre _ ih => exact .step (.refused fetch pre) (ih stop)
  | call fetch pre _ _ _ _ _ ih | native fetch pre _ _ _ _ ih => exact .step (.reply fetch pre) (ih stop)

theorem leaves (run : Provider.Execution g policy oracle (Machine.frame q args) [] m h (.returned bit out) n k) :
    Leaves q bit out 0 (entrySlots q args) := by
  obtain ⟨_,trace⟩ := Vive.Compiler.Correspondence.Marked.History.ofExecution run
  exact path trace rfl

def ResultLess (d : Domain q) (i : Nat) (a : d.State) :=
  ∀ {s n out}, d.holds a n s → Leaves q true out i s → d.rank out < n

def positive (q : CheckedProc) (i : Nat) := q.code[i]?.any (· matches .ret true)

theorem ResultLess.next {d : Domain q} {a : d.State} (exit_ : positive q i → d.done a)
    (paths : ∀ p ∈ d.next i a, ResultLess d p.1 p.2) : ResultLess d i a := by
  intro _ _ _ seen run
  cases run with
  | here hit => exact d.less (exit_ (by simp [positive,hit])) seen
  | step turn rest =>
    obtain ⟨b,ok,tail⟩ := d.step seen turn
    exact paths _ ok tail rest

private def search (d : Domain q) : Nat → (pc : Nat) → (state : d.State) → Option (PLift (ResultLess d pc state))
  | 0,_,_ => none
  | n+1,i,a => do
    if ended : positive q i → d.done a then
      let ⟨next⟩ ← collect (fun (p : Nat × d.State) => search d n p.1 p.2) (d.next i a)
      return ⟨ResultLess.next ended next⟩
    none

def sameInput (q : CheckedProc) := q.decl.locals.all (·.byteSource.isNone)

theorem initialSlot (ok : sameInput q) (args : Slots) (i : Nat) : (entrySlots q args)[i]! = args[i]! := by
  by_cases h : i < args.size
  · simp [getElem!_def,entrySlots,Array.getElem?_append_left h]
  have free := entry_vacant (proc := q) (args := args) (i := i) (by omega) (by
    cases slot : q.decl.locals[i-args.size]? with
    | none => rfl
    | some s => exact List.all_eq_true.mp ok _ (List.mem_of_getElem? slot))
  rw [getElem!_neg args i h]
  simp only [getElem!_def]
  cases hit : (entrySlots q args)[i]? <;> simp [hit] at free
  · rfl
  · exact free

def Reduces (w : Weight) (q : CheckedProc) (i : Nat) :=
  ∀ args out, Leaves q true out 0 (entrySlots q args) → w out[i]! < w args[i]!

def reduced (q : CheckedProc) (w : Weight) (slot : Nat) (table : (pc : Nat) → Effects q (usingSlot w slot) pc) :
    Option (PLift (Reduces w q slot)) := do
  if ok : sameInput q then
    let d := Effects.domain _ table
    let ⟨proof⟩ ← search d (q.code.size+1) 0 d.start
    return ⟨by
      intro args out run
      have h := proof (d.init _) run
      change w out[slot]! < w (entrySlots q args)[slot]! at h
      rwa [initialSlot ok] at h⟩
  none

def pop? (q : CheckedProc) : Option ((i : Nat) × PLift (Reduces count q i)) := do
  let some (.step (.take i _) ..) := (q.code[0]? : Option Instr) | none
  return ⟨i, ← reduced q count i (takes q i)⟩

end ViveProofs.Ownership.Termination
