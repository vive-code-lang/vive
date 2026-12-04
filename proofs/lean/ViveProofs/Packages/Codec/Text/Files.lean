-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Text.Reader
import ViveProofs.Diagnostics.Editor.Execution

namespace ViveProofs.Packages.Codec.Text
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Diagnostics.Editor (Returned)
namespace Files
local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))
variable {α : Type} [FromJson α]

def contents (file : String) := IO.FS.readFile file

def fetch (file : String) : IO α := do
  IO.ofExcept (fromJson? (← Vive.JsonInput.readFile file))

theorem file (x : α) : Returned (fetch path) u x v ↔ ∃ doc, Returned (contents path) u doc v ∧ read doc = .ok x := by
  unfold fetch Vive.JsonInput.readFile
  simp only [Returned.then_,Returned.lifted]
  constructor
  · rintro ⟨j,_,⟨doc,_,get,parse,rfl⟩,typed,rfl⟩
    refine ⟨doc,get,?_⟩
    unfold read decode; rw [parse]; exact typed
  · rintro ⟨doc,get,ok⟩
    obtain ⟨j,parse,typed⟩ := Result.bind_ok ok
    exact ⟨j,v,⟨doc,v,get,parse,rfl⟩,typed,rfl⟩

theorem all (paths : List String) (values : List α) :
    Returned (paths.mapM fetch) u values v ↔ ∃ docs, Returned (paths.mapM contents) u docs v ∧ docs.mapM read = .ok values := by
  induction paths generalizing values u with
  | nil =>
    constructor
    · intro ran
      obtain ⟨rfl,rfl⟩ := Returned.given.mp ran
      exact ⟨[],rfl,rfl⟩
    · rintro ⟨_,ran,ok⟩
      obtain ⟨rfl,rfl⟩ := Returned.given.mp ran
      cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    constructor
    · intro yes
      obtain ⟨val,s,first,more⟩ := Returned.then_.mp yes
      obtain ⟨vs,_,rest,done⟩ := Returned.then_.mp more
      obtain ⟨rfl,rfl⟩ := Returned.given.mp done
      obtain ⟨doc,one,typed⟩ := (file val).mp first
      obtain ⟨ds,tail,parsed⟩ := (ih vs).mp rest
      refine ⟨doc::ds,?_,?_⟩
      · rw [List.mapM_cons]
        exact Returned.then_.mpr ⟨doc,s,one,Returned.then_.mpr ⟨ds,_,tail,rfl⟩⟩
      · rw [List.mapM_cons,typed,parsed];rfl
    · rintro ⟨ds,ran,ok⟩
      rw [List.mapM_cons] at ran
      obtain ⟨doc,s,one,more⟩ := Returned.then_.mp ran
      obtain ⟨xs,_,rest,done⟩ := Returned.then_.mp more
      obtain ⟨rfl,rfl⟩ := Returned.given.mp done
      rw [List.mapM_cons] at ok
      obtain ⟨val,typed,more⟩ := Result.bind_ok ok
      obtain ⟨vs,tail,done⟩ := Result.bind_ok more
      cases done
      exact Returned.then_.mpr ⟨val,s,(file _).mpr ⟨doc,one,typed⟩,
        Returned.then_.mpr ⟨vs,_,(ih vs).mpr ⟨xs,rest,tail⟩,rfl⟩⟩
end Files

end ViveProofs.Packages.Codec.Text
