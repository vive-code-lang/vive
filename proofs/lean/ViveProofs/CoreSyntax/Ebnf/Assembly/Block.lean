-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Assembly.Groups
import ViveProofs.CoreSyntax.Ebnf.Framed

/-! The newline following each row, the three frame clauses and the
    closing marker together derive the original block production. -/
namespace ViveProofs.CoreSyntax.Ebnf.Assembly
open Grammar (Derives)
open Grammar.Rule (ref many)
open Vive.Core (Line)

def content (src : List Line) := src.flatMap fun ln => ln.words ++ ["\n"]
def finish := ["end","\n"]
def words (name : String) (s : Segments) (body : List Line) :=
  atoms ["private","asm","proc",name] ++ (s.groups ++ atoms (content body ++ finish))

private theorem unpack (ws : List String) : (atoms ws).flatten = ws := by
  induction ws with
  | nil => rfl
  | cons x _ ih => exact congrArg (x :: ·) ih

theorem original (s : Segments) (body : List Line) :
    (words name s body).flatten = ["private","asm","proc",name] ++ s.words ++ ["\n"] ++ content body ++ finish := by
  simp [words,unpack,Segments.flatten]

private theorem newline : Accepts g nl ["\n"] := .token rfl

private theorem Members.derives (h : Members g xs) : Accepts g rows (content xs) := by
  induction xs with
  | nil => exact .nil
  | cons ln xs ih =>
    exact .more (.seq (h ln (.head _)) newline) (ih (fun x m => h x (.tail _ m)))

theorem Group.derives (r : Rules g) (h : Group g src) : Accepts g part (content src) := by
  obtain ⟨hd,ms,_,rfl,head,first,tail⟩ := h
  apply Derives.ref (r.forms "assembly-section" section_ (by simp [shapes]))
  have start : Accepts g (.literal "target") ["target"] := .literal rfl
  have shape := Derives.seq start (Derives.seq first (Derives.seq newline tail.derives))
  simpa [content,head] using shape

private theorem Groups.split (r : Rules g) (gs : Groups g src) :
    ∃ a b, content src = a ++ b ∧ Accepts g part a ∧ Accepts g (many part) b := by
  induction gs with
  | one hd => exact ⟨_,[],(List.append_nil _).symm,hd.derives r,.nil⟩
  | next hd _ ih =>
    obtain ⟨a,b,e,first,rest⟩ := ih
    refine ⟨_,a ++ b,?_,hd.derives r,.more first rest⟩
    rw [← e]; apply List.flatMap_append

theorem Groups.derives (r : Rules g) (gs : Groups g src) : Accepts g sections (content src ++ finish) := by
  obtain ⟨a,b,e,first,rest⟩ := gs.split r
  rw [e,List.append_assoc]
  exact .seq first (.seq rest (.seq (literal_iff.mpr rfl) newline))

theorem Rules.derives (r : Rules g) (n : Header.Name name) (f : Segments.Forms s frame) (gs : Groups g src) :
    Grouped g (ref "storage-assembly") (words name s src) := by
  have sig := (r.methods.form s).mpr ⟨frame,f⟩
  have body := grouped (gs.derives r)
  have id : Grouped g (.token "NAME") [[name]] := grouped (name_iff.mpr ⟨name,rfl,n⟩)
  have lit (w : String) : Grouped g (.literal w) [[w]] := .literal (beq_self_eq_true _)
  apply Derives.ref (r.forms "storage-assembly" block (by simp [shapes]))
  have worker := Derives.seq (lit "proc") (Derives.seq id (Derives.seq sig body))
  have start := Derives.seq (lit "private") (Derives.seq (lit "asm") worker)
  exact start

end ViveProofs.CoreSyntax.Ebnf.Assembly
