-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Custody.Parts
import Vive.Compiler.Correspondence.Framed.PreparedReference

/-! Locate a logical call in its typed lexical schedule. For a retained
    scalar operand, follow the evaluated value through its snapshot and
    any preparation copy to the exact argument position. -/
namespace Vive.Compiler.Correspondence.Framed
open Core Core.Reference
open Frame (Lifetime)

namespace Invocation

def input (p : Frame.Order.Program) (place : String) : InputAccess → Result (Arg × Lifetime.Mode)
  | none => (Capture.operand p.script place).map (·, .value)
  | some (kind,fields) => do
    let .reg root ← Capture.operand p.script place | throw "field operand requires storage"
    let (base,path) ← FieldLoan.locate p root fields kind
    return (.reg base, .selected kind path)

theorem input.selected (sample : input p place (some (kind,fields)) = .ok (arg,mode)) :
    ∃ owner base path, Capture.operand p.script place = .ok (.reg owner) ∧
      FieldLoan.locate p owner fields kind = .ok (base,path) ∧ arg = .reg base ∧ mode = .selected kind path := by
  obtain ⟨x,hit,rest⟩ := Result.bind_ok sample
  cases x with
  | lit _ => contradiction
  | reg i =>
    obtain ⟨⟨base,path⟩,part,eq⟩ := Result.bind_ok rest
    cases eq
    exact ⟨i,base,path,hit,part,rfl,rfl⟩

def Argument (i : Invocation) (sig : Source.Signature) (name : String) (j slot : Nat) : Prop :=
  ∃ f, sig.formals[j]? = some f ∧ f.name = name ∧ f.live = true ∧ i.args[j]? = some slot

def argument (i : Invocation) (sig : Source.Signature) (name : String) : Result (Nat × Nat) := do
  let some pos := sig.formals.findIdx? (fun f => f.name == name && f.live) | throw s!"missing live input '{name}'"
  let some slot := i.args[pos]? | throw s!"missing input position {pos} for '{name}'"
  return (pos,slot)

theorem position {name : String} {i : Invocation} {sig : Source.Signature} (found : i.argument sig name = .ok (j,k)) :
    i.Argument sig name j k := by
  unfold argument at found
  split at found
  · rename_i pos hit
    split at found
    · rename_i slot actual
      cases found
      obtain ⟨bound,h,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
      have marks : sig.formals[j].name = name ∧ sig.formals[j].live := by simpa using h
      exact ⟨sig.formals[j],List.getElem?_eq_getElem bound,marks.1,marks.2,actual⟩
    · contradiction
  · contradiction

/-- The final operand usually is the saved place itself. A preparation
    copy can instead place it in a private actual slot. -/
private def publication (s : Frame.Order.Program) (i : Invocation) (initial : Nat) (saved : Arg)
    (actual : Nat) : Nat :=
  if saved = .reg actual then i.pc else
    ((List.range' initial (i.pc-initial)).find? fun pc => match s.read pc with
      | some (.step op ..) => decide (Lifetime.Copy op saved (.reg actual))
      | _ => false).getD i.pc

private def staging (r : InputRead) (s : Frame.Order.Program) (i : Invocation)
    (first : Nat) (saved : Arg) (actual : Nat) : Result (Arg × Nat × Nat × Nat) := do
  match r.middle? with
  | none => return (saved,actual,0,publication s i first saved actual)
  | some (tmp,label) =>
    let .reg slot := saved | throw "projected actual requires storage"
    let head ← Capture.operand s.script tmp
    let pos ← Capture.lookup s.script label
    return (head,slot,i.pc-publication s i pos saved actual,pos)

def resolve (s : Frame.Order.Program) (i : Invocation) (arg : NamedInput) (r : InputRead)
    (actual : Nat) : Result (Capture × Lifetime.Mode) := do
  let (src,mode) ← input s r.place r.access
  let saved ← Capture.operand s.script arg.actual
  let first ← Capture.lookup s.script r.first
  let (held,storage,offset,commit) ← staging r s i first saved actual
  return (⟨src,held,actual,storage,offset,first,commit⟩,mode)

theorem resolve_source (h : resolve s i arg r actual = .ok (c,mode)) :
    input s r.place r.access = .ok (c.value,mode) ∧ Capture.lookup s.script r.first = .ok c.readAt ∧ c.destination = actual := by
  obtain ⟨⟨_,_⟩,src,rest⟩ := Result.bind_ok h
  obtain ⟨_,_,rest⟩ := Result.bind_ok rest
  obtain ⟨_,at_,rest⟩ := Result.bind_ok rest
  obtain ⟨⟨_,_,_,_⟩,_,eq⟩ := Result.bind_ok rest
  cases eq
  exact ⟨src,at_,rfl⟩

def Holds (s : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) (sig : Source.Signature)
    (arg : NamedInput) :=
  ∃ pos slot, inv.Argument sig arg.formal pos slot ∧ ∀ r, arg.read? = some r →
    ∃ c mode, resolve s inv arg r c.destination = .ok (c,mode) ∧ c.Valid s q inv.pc mode ∧
      Prepared s q inv.pc slot c.destination (byReference s.script slot r.place r.access) ∧ Custody.Owned s q slot r.place r.access ∧
      ∀ w ∈ inv.windows, w.position ≠ pos

private def checked (s : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) (sig : Source.Signature)
    (arg : NamedInput) : Result (PLift (Holds s q inv sig arg)) := do
  match h : inv.argument sig arg.formal with
  | .error e => throw e
  | .ok (pos,slot) =>
    match item : arg.read? with
    | none => return ⟨pos,slot,position h,by simp [item]⟩
    | some r =>
      let ref := byReference s.script slot r.place r.access
      let held ← if ref then do
        let .reg dst ← Capture.operand s.script arg.actual | throw "a borrowed word requires storage"
        pure dst
      else pure slot
      match hc : resolve s inv arg r held with
      | .error e => throw e
      | .ok (c,mode) =>
        if valid : c.Valid s q inv.pc mode ∧ Prepared s q inv.pc slot c.destination ref ∧
            ∀ w ∈ inv.windows, w.position ≠ pos then
          let own ← Custody.check s q slot r.place r.access
          return ⟨pos,slot,position h,fun r' eq => by
            cases Option.some.inj (eq.symm.trans item)
            exact ⟨c,mode,by rwa [(resolve_source hc).2.2],valid.1,valid.2.1,own.down,valid.2.2⟩⟩
        else throw s!"operand '{arg.formal}' may change before invocation"

def all (s : Frame.Order.Program) (q : CheckedProc) (inv : Invocation) (sig : Source.Signature) :
    (xs : List NamedInput) → Result (PLift (∀ arg ∈ xs, Holds s q inv sig arg))
  | [] => .ok ⟨by simp⟩
  | x :: xs => do
    let head ← checked s q inv sig x
    let rest ← all s q inv sig xs
    return ⟨List.forall_mem_cons.mpr ⟨head.down,rest.down⟩⟩
theorem restored (inv : Invocation) {slots : Slots} {pos : Nat}
    (position : inv.args[pos]? = some slot) (inside : slot < slots.size)
    (last : slot ∉ inv.args.drop (pos+1)) (reply : Slots) :
    (restoreArgs (moveArgs slots inv.args) inv.args reply)[slot]? = some reply[pos]! := by
  obtain ⟨bound,hit⟩ := List.getElem?_eq_some_iff.mp position
  have parts : inv.args.take pos ++ slot :: inv.args.drop (pos+1) = inv.args := by
    rw [←hit,←List.drop_eq_getElem_cons bound,List.take_append_drop]
  have ok := Range.restore_last_actual (moveArgs slots inv.args) reply (inv.args.take pos) (inv.args.drop (pos+1))
    slot (by rw [moveArgs_size]; exact inside) last
  simpa [parts,List.length_take,Nat.min_eq_left (Nat.le_of_lt bound)] using ok

end Invocation
end Vive.Compiler.Correspondence.Framed
