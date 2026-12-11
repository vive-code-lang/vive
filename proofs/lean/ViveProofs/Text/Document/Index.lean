-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Document
import ViveProofs.Text.Coordinates.Lookup

/-! Surface line starts count scalars and share the multibyte index
    with editor documents. -/
namespace ViveProofs.Text.Document

open Vive.Surface
open Authoring (Document)

def breaks (at_ : Nat) : List Char → List Nat
  | [] => []
  | c::rest => if c = '\n' then (at_+1)::breaks (at_+1) rest else breaks (at_+1) rest

def lines (text : String) := 0 :: breaks 0 text.toList

open Vive.Source.Encoding (Offset Wide)

private theorem origins (p : Offset) (cs : List Char) :
    Coordinates.lines Offset.scalar p cs = breaks p.scalar cs := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => simp only [Coordinates.lines,breaks,ih,Wide.after]

structure Indexed (text : String) (d : Document) : Prop where
  source : d.text = text
  starts : d.starts.toList = lines text
  wide : d.wide.toList = Coordinates.marks default text.toList

theorem indexed (text : String) : Indexed text (Document.ofString text) := by
  have facts := Coordinates.indexed text Offset.scalar
  rw [origins] at facts
  exact ⟨rfl,facts.1,facts.2⟩

theorem Indexed.length (h : Indexed text d) : d.characterLength = text.length :=
  congrArg String.length h.source

end ViveProofs.Text.Document
