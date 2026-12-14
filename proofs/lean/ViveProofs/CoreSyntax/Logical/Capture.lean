-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Logical.Span

/-! Recover the exact characters of an indented body from its
    indexed header. The body retains every LF before the next
    top-level row, including a possible terminal LF at EOF. -/
namespace ViveProofs.CoreSyntax.Logical
open Vive.Source.Rows (Row Cursor indented)
open Text (Suffix)

def Remaining (s : String) (r : Row) (src : List Char) :=
  Suffix s r.after.byte src ∨ (r.slice.stopPos.byteIdx = s.utf8ByteSize ∧ src = [])

theorem remaining (auth : File.Authored s r) : ∃ src, Remaining s r src := by
  by_cases lf : r.slice.stopPos.byteIdx < s.utf8ByteSize
  · obtain ⟨src,tail⟩ := auth.after lf
    exact ⟨src,.inl tail⟩
  · exact ⟨[],.inr ⟨Nat.le_antisymm auth.boundary.valid (Nat.le_of_not_gt lf),rfl⟩⟩

def Capture (text : String) (r : Row) (code : String) (stop : Cursor) :=
  ∃ src body tail pad, Remaining text r src ∧ Span 0 src body tail pad ∧
    code = String.mk body ∧ stop = endpoint r.after body pad

private theorem empty_span (h : Span 0 [] body after pad) : body = [] ∧ pad = 0 := by
  generalize eq : ([] : List Char) = src at h
  cases h <;> simp_all

private theorem captured (auth : File.Authored text r) (input : Capture text r code stop) :
    indented r = (code,stop) := by
  obtain ⟨src,body,tail,pad,begin_,included,rfl,rfl⟩ := input
  unfold indented Vive.Source.Rows.BodyRange.read
  rw [auth.source]
  rcases begin_ with h | ⟨limit,rfl⟩
  · have seek := included.seeks h
    rw [included.split] at h
    let end_ := endpoint r.after body pad
    change (text.extract ⟨r.after.byte⟩ ⟨(Vive.Source.Rows.bodyEnd text r.after).byte⟩,Vive.Source.Rows.bodyEnd text r.after) = _
    rw [seek]
    exact congrArg (fun contents => (contents,end_)) (h.extract_pad included.past)
  · obtain ⟨rfl,rfl⟩ := empty_span included
    have over : ¬ r.after.byte < text.utf8ByteSize := by simp [Row.after,limit]
    have nil (i : Nat) : text.extract ⟨i⟩ ⟨i⟩ = "" := by unfold String.extract; simp
    simp [Vive.Source.Rows.bodyEnd,Vive.Source.Rows.seek,Vive.Source.Rows.seekBy,over,nil,endpoint]

theorem indented_iff (auth : File.Authored text r) : indented r = (code,stop) ↔ Capture text r code stop := by
  constructor
  · intro h
    obtain ⟨src,start⟩ := remaining auth
    obtain ⟨body,_,pad,span⟩ := Span.exists 0 src
    have it : Capture text r (String.mk body) (endpoint r.after body pad) := ⟨_,_,_,_,start,span,rfl,rfl⟩
    cases (captured auth it).symm.trans h
    exact it
  · exact captured auth

theorem indexed_iff (found : (Vive.Source.Rows.all text)[i]? = some r) :
    indented r = (code,stop) ↔ r.number = i+1 ∧ Capture text r code stop := by
  obtain ⟨line,auth⟩ := File.lookup found
  simp [indented_iff auth,line]

theorem Capture.bounds (x : Capture text r code stop) : r.after.byte ≤ stop.byte ∧ r.after.number ≤ stop.number := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := x
  simp only [endpoint]; omega

theorem Span.pad (x : Span depth src body rest n) : n = 0 ∨ n = 1 := Span.padded x

theorem Capture.coordinates (x : Capture text r code stop) :
    ∃ pad, (pad = 0 ∨ pad = 1) ∧ stop.byte = r.after.byte + code.utf8ByteSize + pad ∧
      stop.number = r.number + code.toList.count '\n' + pad := by
  obtain ⟨_,_,_,n,_,span,rfl,rfl⟩ := x
  exact ⟨n,span.pad,rfl,rfl⟩

end ViveProofs.CoreSyntax.Logical
