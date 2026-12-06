-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Invocations

/-! Edit and move operands identify storage in the caller's frame.
    Their value is the one in that place at the moment of invocation.
    A reply restores the corresponding formal, including vacancy. -/
namespace Vive.Compiler.Correspondence.Framed.Address
open Core Reference

/-- A byte layout selects a descriptor on the same storage. Keep the
    owner in the separation check even though the call passes a window. -/
def byteSelector (script : Frame.Script) (path : String × List String) : Bool :=
  if path.2.isEmpty then false else
  match Capture.operand script path.1 with
  | .ok (.reg i) => (Check.slotAt (ValueInputs.bodyScope script.frame) i).ty.isByteView
  | _ => false

def storagePath (script : Frame.Script) (path : String × List String) :=
  (path.1, if byteSelector script path then [] else path.2)

def direct (script : Frame.Script) (scope : PlaceScope) : Surface.Expr → Option (String × List String)
  | .unary op arg =>
    if op.text == "edit" || op.text == "move" then (scope.path? arg).map (storagePath script) else none
  | _ => none

def key (path : String × List String) := ".".intercalate (path.1 :: path.2)

abbrev Stored (p : Frame.Order.Program) (source : String × List String) (owner slot : Nat) :=
  Capture.operand p.script source.1 = .ok (.reg owner) ∧ FieldLoan.locate p owner source.2 = .ok (slot,{})

theorem Stored.follows {state : Slots} (h : Stored p source owner slot) :
    FieldLoan.Follows p state owner source.2 value ↔ state[slot]? = some (some value) := by
  rw [FieldLoan.Follows.read h.2]
  unfold readPlace readRoot liveAt
  cases state[slot]? with
  | none => simp [Option.join,Bind.bind,Except.bind,throw,throwThe]
  | some x => cases x <;> simp [Option.join,readFields,Bind.bind,Except.bind,throw,throwThe,pure,Except.pure]

abbrev At (inv : Invocation) (program : Frame.Order.Program) (sig : Source.Signature) (width : Nat)
    (source : String × List String) (formal : String) (pos slot : Nat) :=
  inv.Argument sig formal pos slot ∧ (∃ owner, Stored program source owner slot) ∧ slot < width ∧
    ∀ w ∈ inv.windows, w.position ≠ pos

def denotes (inv : Invocation) (program : Frame.Order.Program) (sig : Source.Signature) (width : Nat)
    (source : String × List String) (formal : String) : Bool :=
  match inv.argument sig formal,Capture.operand program.script source.1 with
  | .ok (j,k),.ok (.reg owner) =>
    match FieldLoan.locate program owner source.2 with
    | .ok (slot,⟨false,[]⟩) => decide (slot = k ∧ k < width ∧ ∀ w ∈ inv.windows, w.position ≠ j)
    | _ => false
  | _,_ => false

theorem denotes_place {program : Frame.Order.Program} (h : denotes inv program sig width source formal = true) :
    ∃ pos slot, At inv program sig width source formal pos slot := by
  unfold denotes at h
  split at h
  · rename_i pos k owner arg origin
    split at h
    · rename_i slot layout
      obtain ⟨eq,rest⟩ := of_decide_eq_true h
      subst slot
      exact ⟨pos,k,Invocation.position arg,⟨owner,origin,layout⟩,rest⟩
    · contradiction
  · contradiction

def Direct (p : Frame.Order.Program) (plan : InvocationPlan) (i : Nat) (term : Surface.Expr) (path : String × List String) :=
  direct p.script plan.arguments.scope term = some path ∧ (plan.arguments.inputs[i]?.bind NamedInput.grant?).isNone = true

def named (p : Frame.Order.Program) (place : String × List String) :=
  match Capture.operand p.script place.1 with
  | .ok (.reg i) => match FieldLoan.locate p i place.2 with
    | .ok (_,⟨false,[]⟩) => true
    | _ => false
  | _ => false

theorem origin (h : named p path) : ∃ owner leaf, Stored p path owner leaf := by
  unfold named at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact ⟨_,_,by assumption,by assumption⟩

abbrev Valid (plan : InvocationPlan) (inv : Invocation) (p : Frame.Order.Program) (width : Nat) :=
  ∀ pair ∈ plan.arguments.expanded.zip plan.arguments.inputs,
    (direct p.script plan.arguments.scope pair.1).all (named p) = true ∧
    (pair.2.grant?.isNone = true → (direct p.script plan.arguments.scope pair.1).all (fun place => key place == pair.2.actual &&
      denotes inv p plan.signature width place pair.2.formal) = true)

theorem Valid.stored {plan : InvocationPlan} (valid : Valid plan inv p width) {k : Nat}
    (source : plan.arguments.expanded[k]? = some term) (explicit_ : direct p.script plan.arguments.scope term = some path) :
    ∃ owner leaf, Stored p path owner leaf := by
  have bound : k < plan.arguments.inputs.length := plan.arguments.count ▸ (List.getElem?_eq_some_iff.mp source).1
  have at_ : (plan.arguments.expanded.zip plan.arguments.inputs)[k]? = some (term,plan.arguments.inputs[k]) :=
    List.getElem?_zip_eq_some.mpr ⟨source,List.getElem?_eq_getElem bound⟩
  have known := (valid _ (List.mem_of_getElem? at_)).1
  exact origin (by simpa [explicit_] using known)

theorem Valid.place {plan : InvocationPlan} (valid : Valid plan inv p width) {k : Nat} {term : Surface.Expr} {path : String × List String}
    (source : plan.arguments.expanded[k]? = some term) (explicit_ : Direct p plan k term path) :
    ∃ x pos slot, plan.arguments.inputs[k]? = some x ∧ x.actual = key path ∧
      At inv p plan.signature width path x.formal pos slot := by
  have bound : k < plan.arguments.inputs.length := plan.arguments.count ▸ (List.getElem?_eq_some_iff.mp source).1
  have get := List.getElem?_eq_getElem bound
  have at_ : (plan.arguments.expanded.zip plan.arguments.inputs)[k]? = some (term,plan.arguments.inputs[k]) :=
    List.getElem?_zip_eq_some.mpr ⟨source,get⟩
  have plain := explicit_.2
  rw [get] at plain
  have known := (valid _ (List.mem_of_getElem? at_)).2 plain
  simp [explicit_.1] at known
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
theorem At.exchange {inv : Invocation} {current actual returned : Slots} {name : String × List String}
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
