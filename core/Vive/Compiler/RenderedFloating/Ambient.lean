-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Ambient.Reader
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

abbrev Entry (p : Checked) (l : Native.Lowering) (u : C.TranslationUnit) :=
  Σ name : String, Certificate p u.definitions name (l.toModule.symbol name)

structure Issued (p : Checked) (l : Native.Lowering) (_root : String) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  leaves : List (Entry p l unit)
  complete : leaves.map Sigma.fst = names p

theorem Issued.covers (h : Issued p l root) (selected : p.findProc? name = some q)
    (ambient : q.decl.nativeLeaf = some (.ambient op)) :
    Nonempty (Certificate p h.unit.definitions name (l.toModule.symbol name)) := by
  rw [Checked.findProc?_eq] at selected
  have member : q ∈ p.procs := List.mem_of_find?_eq_some selected
  have eq : q.decl.name = name := by simpa using List.find?_some selected
  have needed : name ∈ names p := List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨member,by simp [ambient]⟩,eq⟩
  rw [← h.complete] at needed
  obtain ⟨⟨_,c⟩,_,rfl⟩ := List.mem_map.mp needed
  exact ⟨c⟩

private def collect (p : Checked) (l : Native.Lowering) (u : C.TranslationUnit)
    (index : Native.FloatingC.Ambient.Index u.definitions) :
    (ns : List String) → Result {xs : List (Entry p l u) // xs.map Sigma.fst = ns}
  | [] => .ok ⟨[],rfl⟩
  | n::ns => do
    let c ← Native.FloatingC.Ambient.inspect p u.definitions n (l.toModule.symbol n) index
    let ⟨xs,eq⟩ ← collect p l u index ns
    return ⟨⟨n,c⟩::xs,congrArg (n::·) eq⟩

def inspect (p : Checked) (l : Native.Lowering) (root : String) : Result (Issued p l root) :=
  match h : l.render with
  | .error e => .error e
  | .ok u => do
    let index := C.Scalar.DefinitionIndex.prepare C.Floating.Ambient.readAdapter u.definitions
    let ⟨leaves,complete⟩ ← collect p l u index (names p)
    return ⟨u,h,leaves,complete⟩

end Vive.Compiler.RenderedFloating.Ambient
