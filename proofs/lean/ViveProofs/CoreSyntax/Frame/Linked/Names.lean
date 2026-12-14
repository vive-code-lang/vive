-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Linked.Inert
import ViveProofs.CoreSyntax.Linked.Renames

/-! Frame headers and checked clause rows are fixed points of
    lexical module-name substitution. Renaming a procedure's name
    also keeps its declaration kind. -/
namespace ViveProofs.CoreSyntax.Schemas.Linked
open Vive.Source (Declaration FileNames)
open Vive.Core (Result)

def Framed (words : List String) := ∃ n fields, Heading n fields words

private theorem restore {ws : List String} (before : ws.head? = some "policy" → 0 < i)
    (after_ : Framed (ws.set (i+1) replacement)) : Framed ws := by
  obtain ⟨n,fields,form⟩ := after_
  cases ws with
  | nil => simp [Heading] at form
  | cons a tail =>
    change Heading n fields (a :: tail.set i replacement) at form
    rcases form with h | h
    · obtain ⟨rfl,more⟩ := List.cons.inj h
      cases tail with
      | nil => simp at more
      | cons x xs => exact ⟨x,xs,.inl rfl⟩
    · obtain ⟨rfl,more⟩ := List.cons.inj h
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (before rfl))
      cases tail with
      | nil => simp at more
      | cons b bs =>
        change b :: bs.set _ _ = "frame" :: n :: fields at more
        obtain ⟨rfl,more⟩ := List.cons.inj more
        cases bs with
        | nil => simp at more
        | cons x xs => exact ⟨x,xs,.inr rfl⟩

private theorem afterKeyword {ws : List String} (other : ("policy" == k) = false)
    (h : Framed (ws.set (ws.idxOf k + 1) v)) : Framed ws := by
  apply restore _ h
  intro head
  obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp head
  rw [List.idxOf_cons,other]
  exact Nat.succ_pos _

theorem renamed (d : Declaration) (h : Framed (d.renameProcedure sym).header.words) : Framed d.header.words :=
  afterKeyword (by split <;> decide) h

theorem Framed.block {d : Declaration} (h : Framed d.header.words) : File.FrameBlock d := by
  obtain ⟨n,fields,form | form⟩ := h <;> exact ⟨n,fields,by simp [Declaration.words,form]⟩

theorem framed (spec : Declared path d f) : Framed d.header.words := by
  obtain ⟨fs,form,vis,_⟩ := spec
  exact ⟨_,_,heading form vis⟩

private theorem callback {d out : Declaration} {f : String → Except String String}
    (ok : d.mapCallback f = .ok out) (h : Framed out.header.words) : Framed d.header.words := by
  rcases ViveProofs.CoreSyntax.Linked.delegated ok with eq | ⟨i,_,_,_,_,_,off,eq⟩
  · subst out
    exact h
  · subst out
    obtain ⟨_,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact restore (fun _ => by omega) h

private theorem fixed (ok : FileNames.bindLine calls site resolve = .ok out) (h : Framed out.words) :
    Framed site.words := by
  obtain ⟨g,rfl⟩ := Diagnostics.Captured.rebound ok
  obtain ⟨n,fields,form⟩ := h
  rw [rebound (heading_inert form)] at form
  exact ⟨n,fields,form⟩

private theorem preserved {names : FileNames} (run : names.linkDeclaration calls d = .ok out)
    (schema : Framed out.header.words) : names.linkFrame d = out := by
  simp only [FileNames.linkDeclaration,pure_bind] at run
  split at run
  · exact Except.ok.inj run
  rename_i ordinary
  have bad (hdr : Framed d.header.words) : False := by
    obtain ⟨_,_,words⟩ := hdr.block
    simp [words] at ordinary
  split at run
  · cases Except.ok.inj run
    obtain ⟨_,_,h|h⟩ := schema <;> have clash := (List.cons.inj h).1 <;> simp at clash
  split at run
  · cases Except.ok.inj run
    obtain ⟨_,_,h|h⟩ := schema <;> have clash := (List.cons.inj h).1 <;> simp at clash
  split at run
  · cases Except.ok.inj run
    exact (bad (afterKeyword (k := "table") (by decide) schema)).elim
  obtain ⟨mapped,cb,run⟩ := Result.bind_ok run
  exfalso
  apply bad
  apply callback cb
  clear bad
  obtain ⟨body,_,run⟩ := Result.bind_ok run
  obtain ⟨candidate,_,run⟩ := Result.bind_ok run
  split at run
  · split at run
    · cases Except.ok.inj run
      exact schema
    · cases Except.ok.inj run
      exact renamed mapped schema
  · obtain ⟨header,ok,run⟩ := Result.bind_ok run
    cases Except.ok.inj run
    change Framed header.words at schema
    exact fixed ok schema

private theorem recover {names : FileNames} (layout : Declared path (names.linkFrame raw) f) :
    ∃ key, Declared path raw {f with key} := by
  unfold FileNames.linkFrame at layout
  split at layout
  · rename_i n fs shape
    simp only at layout
    split at layout
    · exact ⟨f.key,layout⟩
    · obtain ⟨spec,header,_,body⟩ := layout
      change "frame" :: _ :: fs = "frame" :: f.key :: spec at header
      have same := (List.cons.inj (List.cons.inj header).2).2
      subst spec
      refine ⟨n,fs,?_,?_,body⟩
      · simp [Vive.Source.Declaration.words,shape]
      · simp [Vive.Source.Declaration.isPrivate,shape]
  · exact ⟨f.key,layout⟩

/-- Linking assigns a key. The declaring file still supplies every field and clause. -/
theorem member {names : FileNames} (linked : names.link m calls = .ok out)
    (has : d ∈ out.declarations.toList) (spec : Declared path d f) :
    ∃ raw ∈ m.declarations.toList, ∃ key, Declared path raw {f with key} := by
  obtain ⟨raw,mem,eq⟩ := (CoreSyntax.Linked.link_rows linked).2.member has
  rw [←preserved eq (framed spec)] at spec
  exact ⟨raw,mem,recover spec⟩

end ViveProofs.CoreSyntax.Schemas.Linked
