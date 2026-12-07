-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested.Inputs
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Reader

/-! Partition assignments by the first subscript that refuses,
    including occupancy and machine-word length guards. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
open Core Reference Library FrameOccupancy.Composition
open Workers (Input branches)

abbrev Trial := Workers.Case
def Trial.ok (t : Trial) := t.spec.ok
def Trial.next (t : Trial) := t.spec.after
def Trial.old (t : Trial) := t.spec.displaced
def Trial.choices (a : Plan) : List Trial := (branches a.path).map (Workers.Case.mk a.path)

structure Chosen (t : Trial) (a : Plan) (x : Input) (y : t.Given) : Prop where
  input : y.val = x
  path : t.keys = a.path

theorem Plan.choose (a : Plan) {x : Input} (place : Workers.Shape rs a.ty a.path a.leaf)
    (typed : Shaped rs (layout rs a.ty) x.storage) :
    ∃ t ∈ Trial.choices a, ∃ y : t.Given, Chosen t a x y := by
  obtain ⟨miss,case_⟩ := place.classify (u:=x.numbers) typed
  exact ⟨⟨a.path,miss⟩,List.mem_map_of_mem case_.branch,⟨x,case_⟩,rfl,rfl⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
