-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Optimize.Borrows.Projection
import Vive.Core.Reference.Operands

/-! A borrowed reference and a projected value both preserve a
selection from their root. The path must use the matching indirection
to start at that value. -/

namespace Vive.Compiler.Optimization.Loans
open Core Reference Borrows

deriving instance DecidableEq for Location
structure Fact where
  slot : Nat
  indirect : Bool
  loc : Location
  deriving DecidableEq

abbrev Facts := List Fact

def value (s : Slots) (loc : Location) := readPlace s loc.base loc.path

def Snapshot (s : Slots) (i : Nat) (loc : Location) (indirect := true) :=
  ∃ v, liveAt s i = .ok (if indirect then .reference v else v) ∧ value s loc = .ok v

def Holds (fs : Facts) (s : Slots) := ∀ p ∈ fs, Snapshot s p.slot p.loc p.indirect

def get (fs : Facts) (i : Nat) (indirect := true) :=
  (fs.find? fun p => p.slot == i && p.indirect == indirect).map Fact.loc

theorem find (ok : Holds fs s) (hit : get fs i indirect = some loc) : Snapshot s i loc indirect := by
  obtain ⟨p,found,rfl⟩ := Option.map_eq_some.mp hit
  have same := List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq] at same
  rw [←same.1,←same.2]
  exact ok p (List.mem_of_find?_eq_some found)

/-- A direct borrow may name the original field. An ordinary
    descriptor still points at its immediate home for copy elimination. -/
def resolve (fs : Facts) (base : Nat) (path : PlacePath) (followValue := false) : Location :=
  if path.indirect || followValue then
    match get fs base path.indirect with
    | some p => p.extend path.fieldsRev
    | none => ⟨base,path⟩
  else ⟨base,path⟩

theorem resolved (ok : Holds fs s) (followValue := false) :
    value s (resolve fs i path followValue) = readPlace s i path := by
  unfold resolve
  split <;> try rfl
  split <;> try rfl
  rename_i loc hit
  obtain ⟨v,read,atRoot⟩ := find ok hit
  unfold value at atRoot ⊢
  rw [Location.extend,readPlace_extend,atRoot]
  simp only [readPlace,readRoot,read,bind,Except.bind,pure,Except.pure]
  cases path.indirect <;> rfl

theorem direct (s : Slots) (i : Nat) : readPlace s i {} = liveAt s i := by
  simp only [readPlace,readRoot,readFields,List.reverse_nil,List.foldlM_nil,Bool.false_eq_true,↓reduceIte,bind_pure]

/-- A reference to the entire current value of another slot. -/
def whole (fs : Facts) (i : Nat) : Option Nat :=
  match get fs i with
  | some ⟨root,false,[]⟩ => some root
  | _ => none

theorem backing (known : Holds fs s) (hit : whole fs i = some j) :
    ∃ v, liveAt s i = .ok (.reference v) ∧ liveAt s j = .ok v := by
  unfold whole at hit
  split at hit <;> try contradiction
  rename_i root h
  cases hit
  obtain ⟨v,ref,here⟩ := find known h
  exact ⟨v,ref,by simpa only [value,direct] using here⟩

end Vive.Compiler.Optimization.Loans
