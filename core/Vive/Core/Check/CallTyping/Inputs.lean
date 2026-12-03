-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.HomeBodies
import Vive.Core.Check.CallTyping.Positions

/-! Checked slot indices and word coordinates retained by argument
    elaboration before it assigns temporary storage. -/
namespace Vive.Core.Check.CallTyping
open Elaboration Result

def Word (slots : Homes.Frame) : Arg → Prop
  | .lit _ => True
  | .reg i => ∃ c, slots[i]? = some c ∧ c.ty = .word

def Bounds (slots : Homes.Frame) (a : Actual) :=
  a.1 < slots.length ∧ ∀ w, a.2 = some w → Word slots w.start ∧ Word slots w.count

theorem Word.extend (h : Word xs a) (pref : xs <+: ys) : Word ys a := by
  cases a
  · exact True.intro
  obtain ⟨tail,rfl⟩ := pref
  obtain ⟨c,cell,type_⟩ := h
  exact ⟨c,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp cell).1]; exact cell,type_⟩

theorem Bounds.extend (h : Bounds xs a) (pref : xs <+: ys) : Bounds ys a :=
  ⟨Nat.lt_of_lt_of_le h.1 pref.length_le, fun w e => ⟨(h.2 w e).1.extend pref,(h.2 w e).2.extend pref⟩⟩

private theorem word (got : wordArg d name = .ok a) : Word (Homes.cells d) a := by
  simp only [wordArg,pure_bind] at got
  obtain ⟨_,_,got⟩ := bind_ok got
  split at got
  · cases got; exact True.intro
  obtain ⟨_,hit,got⟩ := bind_ok got
  cases got
  obtain ⟨s,at_,t⟩ := typedSlot_found hit
  exact ⟨Homes.cell s,by simp [Homes.cells,at_],t⟩

private theorem index (got : slotIndex d name = .ok i) : i < (Homes.cells d).length := by
  obtain ⟨m,rfl⟩ := (slotIndex_iff ..).mp got
  simpa [Homes.cells] using List.idxOf_lt_length m

def Positioned (pos : Nat) (a : Actual) := ∀ w, a.2 = some w → w.position = pos

theorem actual (run : callActual d name pos = .ok a) : Bounds (Homes.cells d) a ∧ Positioned pos a := by
  simp only [callActual,pure_bind] at run
  split at run
  · obtain ⟨_,hit,run⟩ := bind_ok run
    cases run
    exact ⟨⟨index hit,by simp⟩,by simp [Positioned]⟩

  repeat' first | split at run | contradiction
  obtain ⟨_,at_,run⟩ := bind_ok run

  split at run <;> try contradiction
  obtain ⟨_,start,run⟩ := bind_ok run
  obtain ⟨_,size,run⟩ := bind_ok run
  cases run
  exact ⟨⟨index at_,fun _ e => by cases Option.some.inj e; exact ⟨word start,word size⟩⟩,
    fun _ e => by cases Option.some.inj e; rfl⟩

def Pending (slots : Homes.Frame) (pos : Nat) : Operand → Prop
  | .discard => True
  | .place _ i w => Bounds slots (i,w) ∧ Positioned pos (i,w)

inductive Inputs (slots : Homes.Frame) : Nat → List Operand → Prop where
  | nil : Inputs slots i []
  | cons (valid : Pending slots i a) (more : Inputs slots (i+1) ops) : Inputs slots i (a::ops)

def spell (d : Proc) (pair : Option String × Nat) : Result Operand := do
  let some name := pair.1 | return .discard
  let (i,w) ← callActual d name pair.2
  return .place name i w

private theorem spelled (ok : spell d (name,k) = .ok op) : Pending (Homes.cells d) k op := by
  unfold spell at ok
  cases name
  · cases ok; exact True.intro
  obtain ⟨⟨_,_⟩,bound,ok⟩ := bind_ok ok
  cases ok
  exact actual bound

theorem inputs {names : List (Option String)} (run : (names.zipIdx k).mapM (spell d) = .ok ops) :
    ops.length = names.length ∧ Inputs (Homes.cells d) k ops := by
  induction names generalizing k ops with
  | nil => cases run; exact ⟨rfl,.nil⟩
  | cons name names ih =>
    change ((name,k)::names.zipIdx (k+1)).mapM (spell d) = _ at run
    rw [List.mapM_cons] at run
    obtain ⟨_,one,run⟩ := bind_ok run
    obtain ⟨_,many,run⟩ := bind_ok run
    cases run
    obtain ⟨width,more⟩ := ih many
    exact ⟨congrArg Nat.succ width,.cons (spelled one) more⟩

end Vive.Core.Check.CallTyping
