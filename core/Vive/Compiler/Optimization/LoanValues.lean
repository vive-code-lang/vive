-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Optimize.Borrows
import Vive.Core.Reference.Primitive

/-! While a loan and its root are unchanged, a Reference descriptor
contains exactly the selected value. Following another indirect path
starts at that selected value. -/

namespace Vive.Compiler.Optimization.Loans
open Core Reference Borrows

deriving instance DecidableEq for Location
abbrev Facts := List (Nat × Location)

def value (s : Slots) (loc : Location) := readPlace s loc.base loc.path

def Snapshot (s : Slots) (loan : Nat) (loc : Location) :=
  ∃ v, liveAt s loan = .ok (.reference v) ∧ value s loc = .ok v

def Holds (fs : Facts) (s : Slots) := ∀ p ∈ fs, Snapshot s p.1 p.2

def get (fs : Facts) (i : Nat) := (fs.find? (·.1 == i)).map Prod.snd

theorem find (ok : Holds fs s) (hit : get fs i = some loc) : Snapshot s i loc := by
  unfold get at hit
  obtain ⟨p,found,rfl⟩ := Option.map_eq_some.mp hit
  have k := List.find?_some found
  have same : p.1 = i := by simpa only [beq_iff_eq] using k
  rw [←same]
  exact ok p (List.mem_of_find?_eq_some found)

def resolve (fs : Facts) (base : Nat) (path : PlacePath) : Location :=
  if path.indirect then
    match get fs base with
    | some p => {p with path := p.path.extend path.fieldsRev}
    | none => ⟨base,path⟩
  else ⟨base,path⟩

theorem resolved (ok : Holds fs s) : value s (resolve fs i path) = readPlace s i path := by
  unfold resolve
  split <;> try rfl
  rename_i indirect
  split <;> try rfl
  rename_i loc hit
  obtain ⟨v,haveLoan,atRoot⟩ := find ok hit
  unfold value at atRoot ⊢
  rw [readPlace_extend,atRoot]
  simp only [readPlace,readRoot,haveLoan,indirect,↓reduceIte,bind,Except.bind,pure,Except.pure]

theorem direct (s : Slots) (i : Nat) : readPlace s i {} = liveAt s i := by
  simp only [readPlace,readRoot,readFields,List.reverse_nil,List.foldlM_nil,Bool.false_eq_true,↓reduceIte,bind_pure]

end Vive.Compiler.Optimization.Loans
