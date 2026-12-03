-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Invocations

/-! Edit and move operands identify storage in the caller's frame.
    Their value is the one in that place at the moment of invocation.
    A reply restores the corresponding formal, including vacancy. -/
namespace Vive.Compiler.Correspondence.Framed.Address
open Core Reference

def direct (scope : PlaceScope) : Surface.Expr → Option String
  | .unary op (.name t) => if op.text == "edit" || op.text == "move" then some (scope.names.place t.text) else none
  | _ => none

abbrev At (inv : Invocation) (script : Frame.Script) (sig : Source.Signature) (width : Nat) (source formal : String)
    (pos slot : Nat) :=
  inv.Argument sig formal pos slot ∧ Capture.operand script source = .ok (.reg slot) ∧ slot < width ∧
    ∀ w ∈ inv.windows, w.position ≠ pos

def denotes (inv : Invocation) (script : Frame.Script) (sig : Source.Signature) (width : Nat)
    (source formal : String) : Bool :=
  match inv.argument sig formal,Capture.operand script source with
  | .ok (j,k),.ok (.reg slot) =>
    decide (slot = k ∧ slot < width ∧ ∀ w ∈ inv.windows, w.position ≠ j)
  | _,_ => false

theorem denotes_place {script : Frame.Script} (h : denotes inv script sig width source formal = true) :
    ∃ pos slot, At inv script sig width source formal pos slot := by
  unfold denotes at h
  split at h
  · rename_i pos k slot input key
    obtain ⟨rfl,rest⟩ := of_decide_eq_true h
    exact ⟨pos,slot,Invocation.position input,key,rest⟩
  · contradiction

abbrev Valid (plan : InvocationPlan) (inv : Invocation) (s : Frame.Script) (width : Nat) :=
  ∀ pair ∈ plan.arguments.expanded.zip plan.arguments.inputs,
    (direct plan.arguments.scope pair.1).all (fun place => place == pair.2.actual &&
      denotes inv s plan.signature width place pair.2.formal) = true

theorem Valid.place {plan : InvocationPlan} (valid : Valid plan inv s width) {k : Nat} {term : Surface.Expr} {name : String}
    (source : plan.arguments.expanded[k]? = some term) (explicit_ : direct plan.arguments.scope term = some name) :
    ∃ x pos slot, plan.arguments.inputs[k]? = some x ∧ x.actual = name ∧
      At inv s plan.signature width name x.formal pos slot := by
  have bound : k < plan.arguments.inputs.length := plan.arguments.count ▸ (List.getElem?_eq_some_iff.mp source).1
  have get := List.getElem?_eq_getElem bound
  have at_ : (plan.arguments.expanded.zip plan.arguments.inputs)[k]? = some (term,plan.arguments.inputs[k]) :=
    List.getElem?_zip_eq_some.mpr ⟨source,get⟩
  have known := valid _ (List.mem_of_getElem? at_)
  simp [explicit_] at known
  obtain ⟨pos,slot,h⟩ := denotes_place known.2
  exact ⟨_,pos,slot,get,known.1.symm,h⟩

abbrev Last (args : List Nat) (slot pos : Nat) := args[pos]? = some slot ∧ slot ∉ args.drop (pos+1)

theorem Last.exists_of_mem {args : List Nat} (used : slot ∈ args) : ∃ j, Last args slot j := by
  induction args with
  | nil => contradiction
  | cons x xs ih =>
    by_cases tail_ : slot ∈ xs
    · obtain ⟨j,hit,last⟩ := ih tail_
      exact ⟨j+1,by simpa using hit,by simpa using last⟩
    · have eq : slot = x := (List.mem_cons.mp used).resolve_right tail_
      exact ⟨0,by simp [eq],by simpa using tail_⟩

theorem Last.max {i : Nat} (last : Last args slot j) (use_ : args[i]? = some slot) : i ≤ j := by
  by_cases h : i ≤ j
  · exact h
  have at_ : (args.drop (j+1))[i-(j+1)]? = some slot := by
    rw [List.getElem?_drop,show j+1+(i-(j+1)) = i by omega]
    exact use_
  exact (last.2 (List.mem_of_getElem? at_)).elim

theorem Last.unique (a : Last args slot i) (b : Last args slot j) : i = j :=
  Nat.le_antisymm (b.max a.1) (a.max b.1)

def Restored (inv : Invocation) (worker caller : Slots) (slot : Nat) :=
  ∃ k, Last inv.args slot k ∧ caller[slot]? = some worker[k]!

theorem Restored.at_ (receipt : Restored inv worker caller slot) (last : Last inv.args slot pos) :
    caller[slot]? = some worker[pos]! := by
  obtain ⟨k,known,eq⟩ := receipt
  rw [known.unique last] at eq
  exact eq

theorem Restored.worker (got : Restored inv (restoreParents parents returned) caller slot)
    (last : Last inv.args slot pos) (plain : ∀ w ∈ inv.windows, w.position ≠ pos)
    (ready : prepareCall slots inv.args inv.windows = .ok (some (actual,parents))) :
    caller[slot]? = some returned[pos]! := by
  rw [got.at_ last]
  have away := (prepare_plain ready plain).2
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,restoreParents_other parents returned away]

/-- In the actual call, the formal receives the complete caller slot.
    On return it receives its last corresponding position in the
    reply, with any window parents restored. -/
theorem At.exchange {inv : Invocation} {current actual returned : Slots} {name : String}
    (h : At inv s sig current.size name formal j slot) (callee : CheckedProc)
    (ready : prepareCall current inv.args inv.windows = .ok (some (actual,parents))) :
    (entrySlots callee actual)[j]? = current[slot]? ∧
      Restored inv returned (restoreArgs (moveArgs current inv.args) inv.args returned) slot := by
  obtain ⟨⟨_,_,_,_,hit⟩,_,bound,plain⟩ := h
  obtain ⟨start,_⟩ := prepare_plain ready plain
  have inside : j < actual.size := by rw [prepare_size ready]; exact (List.getElem?_eq_some_iff.mp hit).1
  constructor
  · rw [entrySlots,Array.getElem?_append_left inside,start,List.getElem?_toArray,List.getElem?_map,hit]
    simp [bound,getElem!_pos current slot bound]
  · obtain ⟨k,last⟩ := Last.exists_of_mem (List.mem_of_getElem? hit)
    exact ⟨_,last,inv.restored last.1 bound last.2 returned⟩

end Vive.Compiler.Correspondence.Framed.Address
