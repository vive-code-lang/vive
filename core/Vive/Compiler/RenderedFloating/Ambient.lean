-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Ambient.Catalog
import Vive.Compiler.RenderedFloating

/-!
# Inspecting the ambient leaves of an emitted translation unit

The source catalog determines the required ambient procedures.
Each selected name is matched to its definition at the actual
lowering's worker symbol. The case of an unsupported declaration
or a missing definition fails inspection of the collection.
-/

namespace Vive.Compiler.RenderedFloating.Ambient

open Core
open Native.FloatingC.Ambient (Certificate)

def names (p : Checked) := (p.procs.filter (fun q => q.decl.nativeLeaf matches some (.ambient _))).map (·.decl.name)

abbrev Family := Checked → List String → String → String → Type
abbrev Lookup (cert : Family) := ∀ p texts name sym, Result (cert p texts name sym)

abbrev EntryWith (cert : Family) (p : Checked) (l : Native.Lowering) (u : C.TranslationUnit) :=
  Σ name : String, cert p u.definitions name (l.toModule.symbol name)

structure IssuedWith (cert : Family) (p : Checked) (l : Native.Lowering) (_root : String) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  leaves : List (EntryWith cert p l unit)
  complete : leaves.map Sigma.fst = names p

theorem IssuedWith.covers (h : IssuedWith cert p l root) (selected : p.findProc? name = some q)
    (ambient : q.decl.nativeLeaf = some (.ambient op)) :
    Nonempty (cert p h.unit.definitions name (l.toModule.symbol name)) := by
  rw [Checked.findProc?_eq] at selected
  have member : q ∈ p.procs := List.mem_of_find?_eq_some selected
  have eq : q.decl.name = name := by simpa using List.find?_some selected
  have needed : name ∈ names p := List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨member,by simp [ambient]⟩,eq⟩
  rw [← h.complete] at needed
  obtain ⟨⟨_,c⟩,_,rfl⟩ := List.mem_map.mp needed
  exact ⟨c⟩

private def collect {α : String → Type} (read : ∀ n, Result (α n)) :
    (ns : List String) → Result {xs : List (Σ name, α name) // xs.map Sigma.fst = ns}
  | [] => .ok ⟨[],rfl⟩
  | n::ns => do
    let c ← read n
    let ⟨xs,eq⟩ ← collect read ns
    return ⟨⟨n,c⟩::xs,congrArg (n::·) eq⟩

def inspectWith (lookup : Lookup cert) (p : Checked) (l : Native.Lowering) (root : String) : Result (IssuedWith cert p l root) :=
  match h : l.render with
  | .error e => .error e
  | .ok u => do
    let fetch := lookup p u.definitions
    let ⟨leaves,complete⟩ ← collect (fun n => fetch n (l.toModule.symbol n)) (names p)
    return ⟨u,h,leaves,complete⟩

abbrev Entry := EntryWith Certificate
abbrev Issued := IssuedWith Certificate

def primitive : Lookup Certificate := fun p ts =>
  let index := C.Scalar.DefinitionIndex.prepare C.Floating.Ambient.readAdapter ts
  fun n s => Native.FloatingC.Ambient.inspect p ts n s index

def inspect := inspectWith primitive

export Native.FloatingC.Ambient (Leaf lookup)

def inspectLeaves := inspectWith lookup

end Vive.Compiler.RenderedFloating.Ambient
