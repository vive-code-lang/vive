-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Moving
import Vive.Core.ScalarForwarding

/-! The ordinary no-window call places each actual in its positional
formal. A write through a unique formal has the same result as writing
the actual directly, including when the other actuals alias each other. -/

namespace Vive.Compiler.Optimization.Transport
open Core Reference

def actuals (s : Slots) (args : List Nat) : Slots := (args.map (s[·]!)).toArray

theorem prepared (s : Slots) (args : List Nat) : prepareCall s args [] = .ok (some (actuals s args,[])) := rfl

def Mirrors (args : List Nat) (s t : Slots) := ∀ {j i : Nat}, args[j]? = some i → t[j]? = some s[i]!

theorem entry (s : Slots) (args : List Nat) (callee : CheckedProc) : Mirrors args s (entrySlots callee (actuals s args)) := by
  intro j i hit
  have inside : j < (actuals s args).size := by simpa [actuals] using (List.getElem?_eq_some_iff.mp hit).1
  rw [entrySlots,Array.getElem?_append_left inside]
  simp [actuals,hit]

theorem Mirrors.live (same : Mirrors args s t) (at_ : args[j]? = some i) (read : liveAt s i = .ok v) :
    liveAt t j = .ok v := by
  have known := FrameOccupancy.Composition.source_slot read
  simp only [liveAt,same at_,known]
  rfl

def mapArg (args : List Nat) : Arg → Option Arg
  | .lit v => some (.lit v)
  | .reg j => (args[j]?).map .reg

theorem Mirrors.word (same : Mirrors args s t) (at_ : mapArg args a = some b) (read : readArg s b = .ok w) :
    readArg t a = .ok w := by
  cases a with
  | lit => cases at_; exact read
  | reg j =>
    obtain ⟨i,hit,rfl⟩ := Option.map_eq_some.mp at_
    obtain ⟨v,seen,tag⟩ := Result.bind_ok read
    simp only [readArg,same.live hit seen,bind,Except.bind]
    exact tag

theorem Mirrors.bytes (same : Mirrors args s t) (at_ : args[j]? = some i) (read : readByteView s i = .ok v) :
    readByteView t j = .ok v := by
  obtain ⟨v,seen,tag⟩ := Result.bind_ok read
  simp only [readByteView,same.live at_ seen,bind,Except.bind]
  exact tag

theorem Mirrors.words (same : Mirrors args s t) (at_ : args[j]? = some i) (read : readWords s i = .ok v) :
    readWords t j = .ok v := by
  obtain ⟨v,seen,tag⟩ := Result.bind_ok read
  simp only [readWords,same.live at_ seen,bind,Except.bind]
  exact tag

theorem Mirrors.restore (same : Mirrors args s t) : restoreArgs (moveArgs s args) args t = s := by
  apply Array.ext_getElem?
  intro i
  apply ScalarInputs.restoreArgs_preserves_slot
  intro j pair
  rw [CallInventory.value_eq_join,same (List.mem_zipIdx_iff_getElem?.mp pair)]
  rfl

private theorem parked (member : i ∈ args) : moveArgs (s.set! i v) args = moveArgs s args := by
  refine Array.ext (by simp [moveArgs_size,Array.set!_eq_setIfInBounds]) ?_
  intro j left right
  rw [←getElem!_pos (moveArgs (s.set! i v) args) j left,←getElem!_pos (moveArgs s args) j right,Ownership.move_at,Ownership.move_at]
  by_cases rest : j ∈ args
  · simp only [rest,↓reduceIte]
  · have other : i ≠ j := fun same => rest (same ▸ member)
    rw [Ownership.set_other _ _ other]

def sole (args : List Nat) (j i : Nat) := args.zipIdx.all fun (slot,k) => slot != i || k == j

def writable (args : List Nat) (size j : Nat) := (args[j]?).any fun i => i < size && sole args j i

private theorem Mirrors.write (same : Mirrors args s t) (addr : args[j]? = some i) (ok : writable args s.size j) :
    Mirrors args (s.set! i v) (t.set! j v) := by
  simp only [writable,addr,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro k slot hit
  by_cases eq : j = k
  · subst k
    cases Option.some.inj (hit.symm.trans addr)
    have valid := (Array.getElem?_eq_some_iff.mp (same addr)).1
    rw [CallInventory.value_eq_join]
    simp [Array.set!_eq_setIfInBounds,ok.1,valid]
  · have alias := List.all_eq_true.mp ok.2 (slot,k) (List.mem_zipIdx_iff_getElem?.mpr hit)
    have apart : i ≠ slot := by simpa [ne_comm,Ne.symm eq] using alias
    rw [Ownership.set_other _ _ apart,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne eq,same hit]

structure Returns (args : List Nat) (initial : Slots) (caller callee : Effect) : Prop where
  exit : callee.ok = caller.ok
  memory : callee.mem = caller.mem
  slots : restoreArgs (moveArgs initial args) args callee.slots = caller.slots

theorem Mirrors.unchanged (same : Mirrors args s t) : Returns args s ⟨b,s,m⟩ ⟨b,t,m⟩ :=
  ⟨rfl,rfl,same.restore⟩

theorem Mirrors.published (same : Mirrors args s t) (addr : args[j]? = some i) (ok : writable args s.size j) :
    Returns args s ⟨b,s.set! i v,m⟩ ⟨b,t.set! j v,m⟩ := by
  have eq := Mirrors.restore (same.write (v := v) addr ok)
  rw [parked (List.mem_iff_getElem?.mpr ⟨j,addr⟩)] at eq
  exact ⟨rfl,rfl,eq⟩

end Vive.Compiler.Optimization.Transport
