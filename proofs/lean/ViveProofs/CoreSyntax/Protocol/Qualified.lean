-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Primitive
import ViveProofs.Text.Split

/-! Qualified library operations have precisely two name components.
    The selected library must be in the physical module imports. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Std (Library Operation)
open Vive.Std.Primitives (lower libraryPrimitive)
open Header (bind_iff)

def qualified (lib : Library) (verb : String) := lib.name ++ "." ++ verb

theorem lib_plain (lib : Library) : '.' ∉ lib.name.toList := by cases lib <;> decide

theorem Primitive.verb (p : Primitive slots lib (name::args) op) : '.' ∉ name.toList := by
  cases p
  case channel h => cases h <;> decide
  all_goals decide

theorem parts (lib : Library) (name : String) (clean : '.' ∉ name.toList) :
    (qualified lib name).splitOn "." = [lib.name,name] := by
  apply (Text.splitOn_two _ '.').mpr
  exact ⟨by simp [qualified],lib_plain lib,clean⟩

theorem complete (lib : Library) (name : String) {token : String} (read : token.splitOn "." = [lib.name,name]) :
    token = qualified lib name := String.ext (by simpa [qualified] using ((Text.splitOn_two token '.').mp read).1)

def Command (slots words : List String) (op : Operation) :=
  ∃ lib verb args, words = qualified lib verb :: args ∧ Primitive slots lib (verb::args) op

private theorem parsed {name : String} (tag : name.splitOn "." = [ns,verb]) :
    lower imports slots (name::args) = .ok op ↔
      ∃ lib, ns = lib.name ∧ lib ∈ imports ∧ Primitive slots lib (verb::args) op := by
  have required (lib : Library) (u : Unit) : lib.requireImport imports = .ok u ↔ lib ∈ imports := import_iff
  simp [lower,tag,bind_iff,library_iff,required,primitive_iff]

theorem lower_iff : lower imports slots words = .ok op ↔ Command slots words op ∧ op.library ∈ imports := by
  constructor
  · intro ok
    cases words with
    | nil => cases ok
    | cons name args =>
      have needed : ∃ ns verb, name.splitOn "." = [ns,verb] := by
        unfold lower at ok
        dsimp only at ok
        split at ok
        · exact ⟨_,_,by assumption⟩
        · cases ok
      obtain ⟨ns,verb,key⟩ := needed
      obtain ⟨lib,rfl,yes,step⟩ := (parsed key).mp ok
      exact ⟨⟨lib,verb,args,by rw [complete lib verb key],step⟩,by rw [step.library]; exact yes⟩
  · rintro ⟨⟨lib,verb,args,rfl,desc⟩,yes⟩
    exact (parsed (parts lib verb desc.verb)).mpr ⟨lib,rfl,desc.library ▸ yes,desc⟩

end ViveProofs.CoreSyntax.Protocol

