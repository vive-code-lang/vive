-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.IndexedSyntax
import Vive.Compiler.Correspondence.Framed.Windows.Read
import Vive.Compiler.Correspondence.Phases

/-! Bind the ordered subscripts of a typed destination and the
    replacement to lexical positions in the selected frame. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed
open Core
open Frame.Order (Phase Phases)
open Windows (Snapshot Coordinate)

structure Index where
  coordinate : Coordinate
  fields : List String
  value : Snapshot

def Index.syntax (i : Index) := (i.coordinate,i.fields)
def Index.phase (i : Index) : Phase := ⟨i.value.first,i.value.ready⟩

structure Assignment where
  indices : List Index
  rhs : Phase
  item : Nat

def Assignment.phases (a : Assignment) : Phases := ⟨a.indices.map Index.phase ++ [a.rhs],a.rhs.ready⟩

abbrev Index.Valid (x : Index) (p : Frame.Order.Program) (q : CheckedProc) (end_ : Nat) :=
  x.coordinate.Known p.script x.value ∧ x.value.Valid p q end_

abbrev Prepared (store : Store) (p : Frame.Order.Program) (q : CheckedProc) (a : Assignment) :=
  a.indices.map Index.syntax = store.selectors ∧
    Capture.lookup p.script store.rhsFirst = .ok a.rhs.first ∧
    Capture.lookup p.script store.rhsReady = .ok a.rhs.ready ∧
    Capture.operand p.script store.item = .ok (.reg a.item) ∧
    a.phases.Valid p ∧ ∀ i ∈ a.indices, i.Valid p q a.rhs.ready

def resolve (s : Frame.Script) : (rows : List (Coordinate × List String)) →
    Result {xs : List Index // xs.map Index.syntax = rows ∧ ∀ x ∈ xs, x.coordinate.Known s x.value}
  | [] => .ok ⟨[],rfl,by simp⟩
  | (coord,fields)::rows => do
    match h : coord.resolve s with
    | .error e => throw e
    | .ok value =>
      if source : coord.direct?.all (· == coord.value) then
        let x := Index.mk coord fields value
        let more ← resolve s rows
        return ⟨x::more.val, by simp [Index.syntax,x,more.property.1], List.forall_mem_cons.mpr ⟨⟨h,source⟩,more.property.2⟩⟩
      else throw "an index has a different lexical value"

def prepare (store : Store) (checks : Frame.Lifetime.Checks p q) :
    Result {a // Prepared store p q a} := do
  let ⟨xs,written,known⟩ ← resolve p.script store.selectors
  match first : Capture.lookup p.script store.rhsFirst, ready : Capture.lookup p.script store.rhsReady,
      item : Capture.operand p.script store.item with
  | .ok lo,.ok hi,.ok (.reg result) =>
    let a := Assignment.mk xs ⟨lo,hi⟩ result
    letI := checks.available
    letI := checks.phases
    if timed : a.phases.Valid p then
      if kept : ∀ i ∈ xs, i.value.Valid p q hi then
        return ⟨a,written,first,ready,item,timed,fun i mem => ⟨known i mem,kept i mem⟩⟩
      else throw "an index may change while evaluating the assignment"
    else throw "an assignment may skip or repeat an evaluation position"
  | _,_,_ => throw "missing replacement or assignment marker"

end Vive.Compiler.Correspondence.Framed.Indexed
