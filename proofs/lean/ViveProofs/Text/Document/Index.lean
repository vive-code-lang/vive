-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Document
import ViveProofs.Text.Cursor

/-! A source document indexes newline boundaries by Unicode scalar
    count. In the presence of multibyte characters, its second table
    also gives the byte offset after each scalar. -/

namespace ViveProofs.Text.Document

open Vive.Surface
open Authoring (Document)

def breaks (at_ : Nat) : List Char → List Nat
  | [] => []
  | c::rest => if c = '\n' then (at_+1)::breaks (at_+1) rest else breaks (at_+1) rest

def ends (pos : Nat) : List Char → List String.Pos
  | [] => []
  | c::rest => ⟨pos+c.utf8Size⟩::ends (pos+c.utf8Size) rest

def lines (text : String) := 0 :: breaks 0 text.toList
def offsets (text : String) := ⟨0⟩ :: ends 0 text.toList

private theorem read {pos : String.Pos} (cs : List Char) (suf : Suffix text pos.byteIdx cs) (unicode : Bool) (ordinal : Nat)
    (starts : Array Nat) (utf8 : Array String.Pos) :
    let d := Document.index text unicode pos ordinal starts utf8
    d.text = text ∧ d.starts.toList = starts.toList ++ breaks ordinal cs ∧
      d.utf8.toList = utf8.toList ++ (if unicode then ends pos.byteIdx cs else []) := by
  induction cs generalizing pos ordinal starts utf8 with
  | nil =>
    have bound : ¬ pos < text.endPos := by
      change ¬pos.byteIdx < text.utf8ByteSize
      rw [suf.empty]
      omega
    rw [Authoring.Document.index,dif_neg bound]
    simp [breaks,ends]
  | cons c cs ih =>
    have bound : pos < text.endPos := suf.inside
    have ch : text.get pos = c := suf.char
    have next : text.next pos = ⟨pos.byteIdx+c.utf8Size⟩ := String.Pos.ext suf.next
    rw [Authoring.Document.index,dif_pos bound]
    simp only [ch,next,breaks,ends,beq_iff_eq]
    have tail := ih (pos := ⟨pos.byteIdx+c.utf8Size⟩) suf.tail (ordinal+1)
    by_cases eq : c = '\n'
    · clear ch; subst c; cases unicode <;> simp [tail]
    · cases unicode <;> simp [tail,eq]

structure Indexed (text : String) (d : Document) : Prop where
  source : d.text = text
  starts : d.starts.toList = lines text
  utf8 : d.utf8.toList = if text.length = text.utf8ByteSize then [] else offsets text

theorem indexed (text : String) : Indexed text (Document.ofString text) := by
  let u := text.length != text.utf8ByteSize
  let xs := if u then #[0] else (#[] : Array String.Pos)
  have facts := read (pos := 0) text.toList (Suffix.start text) u 0 #[0] xs
  refine ⟨facts.1,facts.2.1,?_⟩
  change (Document.index text u 0 0 #[0] xs).utf8.toList = _
  rw [facts.2.2]
  by_cases ascii : text.length = text.utf8ByteSize <;> simp [u,xs,ascii,offsets]

@[simp] theorem ends_length (i : Nat) (cs : List Char) : (ends i cs).length = cs.length := by
  induction cs generalizing i <;> simp [ends, *]

theorem Indexed.length (h : Indexed text d) : d.characterLength = text.length := by
  unfold Authoring.Document.characterLength
  have size := congrArg List.length h.utf8
  have eq : text.length = text.toList.length := rfl
  by_cases ascii : text.length = text.utf8ByteSize
  · simp [ascii] at size
    simp [size,h.source,ascii]
  · simp [ascii, offsets] at size
    have ne : d.utf8 ≠ #[] := by intro e; simp [e] at size
    simp [ne,size,eq]

end ViveProofs.Text.Document
