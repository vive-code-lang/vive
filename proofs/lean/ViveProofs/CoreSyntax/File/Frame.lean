-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Region

/-! A physical frame keeps its publication marker, header and
    clause rows. Imported nominal types preserve the entire
    declaration, including its source file and row coordinates. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)

def FrameSite (file : Option String) (rows : List Row) (d : Declaration) :=
  ∃ pre head body last rest, rows = pre ++ head :: (body ++ rest) ∧
    Unfinished body ∧ Earlier [last] (head::body) ∧ Blocks.frameEnd last ∧ d = addRows (File.layout (headerAt file head)) file body

theorem Document.frameEnd (doc : Document text rows stop) (split : rows = pre ++ r :: rest) :
    Blocks.frameEnd r = (rest.head?.all fun next => Rows.topLevel next.slice) := by
  have mem : r ∈ rows := by simp [split]
  have source := (Stream.authored doc (Text.Suffix.start _) _ mem).source
  cases doc.trace.after split with
  | eof end_ => simp [Blocks.frameEnd,source,end_]
  | step inside eq _ => simp [Blocks.frameEnd,source,eq,Nat.not_le.mpr inside]

private theorem first_boundary (doc : Document text rows stop) (split : rows = pre ++ head :: (body ++ rest))
    (span : head :: body = lead ++ [last]) (past : ∀ r ∈ lead, Blocks.frameEnd r = false)
    (end_ : Blocks.frameEnd last) :
    (∀ r ∈ body, Rows.topLevel r.slice = false) ∧ (rest.head?.all fun next => Rows.topLevel next.slice) := by
  induction body generalizing head pre lead with
  | nil =>
    have eq := congrArg List.getLast? span
    simp at eq
    subst head
    exact ⟨by simp, by simpa [doc.frameEnd split] using end_⟩
  | cons r tail ih =>
    cases lead with
    | nil => simp at span
    | cons first lead =>
      obtain ⟨rfl,t⟩ := List.cons.inj span
      have here := past _ List.mem_cons_self
      rw [doc.frameEnd split] at here
      have more : rows = (pre ++ [head]) ++ r :: (tail ++ rest) := by simp [split]
      obtain ⟨all,done⟩ := ih more t (fun x m => past _ (List.mem_cons_of_mem _ m))
      exact ⟨List.forall_mem_cons.mpr ⟨here,all⟩,done⟩

/-- A physical frame retains all its clause rows up to the first
    top-level row, or through EOF if there is no next declaration. -/
theorem FrameSite.indented (site : FrameSite file rows d) (doc : Document text rows stop) :
    ∃ pre head body rest, rows = pre ++ head :: (body ++ rest) ∧
      d = addRows (File.layout (headerAt file head)) file body ∧
      (∀ r ∈ body, Rows.topLevel r.slice = false) ∧ (rest.head?.all fun next => Rows.topLevel next.slice) := by
  obtain ⟨pre,head,body,last,rest,split,_,⟨lead,span,prior⟩,closed,same⟩ := site
  exact ⟨pre,head,body,rest,split,same,first_boundary doc split span prior closed⟩

theorem Region.frame (region : Region types file rows d) (kind : FrameBlock d) : FrameSite file rows d := by
  obtain ⟨pre,head,body,rest,first,span,start,inside,done,rfl⟩ := region
  have frame : FrameBlock first := by
    unfold FrameBlock Declaration.words at kind
    rw [Names.header] at kind
    exact kind
  rw [Boundary,if_pos frame.head] at done
  obtain ⟨last,prior,closed⟩ := done
  rw [start.layout frame]
  exact ⟨pre,head,body,last,rest,span,inside,prior,closed,Names.without_procedure _ rfl⟩

theorem frame_site (physical : direct text) (cache : Original prepared?)
    (read : Vive.Source.parseCore text file imports prepared? = .ok m)
    (member : d ∈ m.declarations.toList) (kind : FrameBlock d) :
    ∃ rows stop, Document text rows stop ∧ FrameSite file rows d := by
  obtain ⟨rows,stop,doc,site⟩ := named_region physical cache read member (.inr kind)
  exact ⟨rows,stop,doc,site.frame kind⟩

end ViveProofs.CoreSyntax.File

