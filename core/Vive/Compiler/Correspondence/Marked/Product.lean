-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Views

/-! The arguments of a nominal product retain their individual
origins through construction and projection. -/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

def Atom.product (values : List Atom) := values.foldr Atom.consField .emptyRecord

def Atom.member (parent : Atom) (index : Nat) : Atom :=
  match parent,index with
  | .emptyRecord, _ => .vacant
  | .consField h _, 0 => h
  | .consField _ tail, i+1 => member tail i
  | .alternative tag _, 0 => .literal tag
  | .alternative _ payload, 1 => payload
  | _, _ => .field parent index

private theorem projection (whole : Atom.value env p = some (.record values)) (i : Nat) :
    (Atom.field p i).value env = values[i]? := by simp [Atom.value,whole]

theorem Atom.member_value (whole : Atom.value env p = some (.record values)) (i : Nat) :
    (Atom.member p i).value env = values[i]? := by
  induction p generalizing i values with
  | emptyRecord => cases whole; simp [member,Atom.value]
  | consField head tail _ ih =>
    obtain ⟨v,first,rest⟩ := Option.bind_eq_some.mp whole
    obtain ⟨v',more,done⟩ := Option.bind_eq_some.mp rest
    cases v' <;> try contradiction
    cases done
    cases i with
    | zero => exact first
    | succ n => exact ih more n
  | alternative tag v =>
    simp only [Atom.value,Option.map_eq_some'] at whole
    obtain ⟨payload,input,eq⟩ := whole
    cases eq
    match i with
    | 0 => rfl
    | 1 => exact input
    | n+2 => simp [member,Atom.value,input]
  | _ => simpa [Atom.member] using projection whole i

def Atom.path (root : Atom) (positions : List Nat) := positions.foldl Atom.member root

private def get (record : Value) (field : Nat) : Result Value := do
  let .record fields := record | throw "reference: expected a record"
  let some v := fields[field]? | throw "reference: invalid field"
  return v

private theorem field (read : get root i = .ok v) (raw : Atom.value env parent = some root) :
    Atom.value env (parent.member i) = some v := by
  unfold get at read
  split at read <;> try contradiction
  split at read <;> try contradiction
  cases read
  rw [Atom.member_value raw]
  assumption

private theorem pathValue (start : Atom.value env parent = some root)
    (read : List.foldlM get root positions = .ok v) : Atom.value env (parent.path positions) = some v := by
  induction positions generalizing parent root with
  | nil => cases read; exact start
  | cons i is ih =>
    obtain ⟨_,selected,rest⟩ := Result.bind_ok read
    exact ih (field selected start) rest

def Atom.readRef : Atom → Atom
  | .reference parent => parent
  | x => .deref x

private theorem raw_ref (ok : Atom.value env (.deref x) = some v) : (Atom.readRef x).value env = some v := by
  cases x <;> try exact ok
  case reference parent =>
    cases h : parent.value env <;> simp [Atom.readRef,Atom.value,h] at ok ⊢
    exact ok

def Atom.place (v : Atom) (place : PlacePath) :=
  (if place.indirect then Atom.readRef v else v).path place.fieldsRev.reverse

theorem Agrees.place (agree : Agrees env regs s) (value : readPlace s i place_ = .ok v) :
    Atom.value env (Atom.place regs[i]! place_) = some v := by
  obtain ⟨base,read,rest⟩ := Result.bind_ok value
  apply pathValue (root := base) _ rest
  obtain ⟨indirect, fields⟩ := place_
  have short : readPlace s i ⟨indirect,[]⟩ = .ok base := by
    simp only [readPlace,read,bind,Except.bind]
    rfl
  cases indirect
  · obtain ⟨_,held,done⟩ := Result.bind_ok read
    cases done
    exact agree.live held
  · exact raw_ref (agree.deref short)

def Registers.values (regs : Registers) (fields : List Nat) := fields.map fun i => regs[i]!

theorem Agrees.product (agree : Agrees env regs slots) (read : fields.mapM (liveAt slots) = .ok values) :
    (Atom.product (regs.values fields)).value env = some (.record values) := by
  induction fields generalizing values with
  | nil => cases read; rfl
  | cons i rest ih =>
    rw [List.mapM_cons] at read
    obtain ⟨v,got,h⟩ := Result.bind_ok read
    obtain ⟨vs,more,done⟩ := Result.bind_ok h
    cases done
    change (Atom.consField regs[i]! (.product (regs.values rest))).value env = some (.record (v :: vs))
    simp [Atom.value,agree.live got,ih more]

def Atom.injected (tag : Nat) : List Atom → Atom
  | [x] => .alternative tag.toUInt64 x
  | xs => .consField (.literal tag.toUInt64) (.product xs)

theorem Agrees.injected (agree : Agrees env regs slots) (read : fields.mapM (liveAt slots) = .ok values) :
    (Atom.injected tag (regs.values fields)).value env = some (.record (.word tag.toUInt64 :: values)) := by
  have held := agree.product read
  unfold Atom.injected
  split
  · rename_i a only
    rw [only] at held
    cases v : a.value env <;> simp [Atom.product,Atom.value,v] at held ⊢
    exact held
  · simp [Atom.value,held]

end Vive.Compiler.Correspondence.Marked
