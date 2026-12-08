-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Sites
import ViveProofs.Parser.Layout.Static.Total

/-! A selected element is one substituted expression per source row.
    The usual expression reader interprets each resulting operand. -/
namespace ViveProofs.Parser.Layout.Static.Elements
open Vive.Surface
open Frame.Logical.Static (Expanded)
open Frame.Logical.Static.Elements (emit)

theorem selection (ok : Frame.Logical.Static.Elements.read codes path ts i close = .ok (f,first,last)) :
    ∃ c, Family.Header (some codes) {path,tokens:=ts,pos:=i} f c ∧
      ts[c.pos]!.text = "=>" ∧ first = c.pos+1 ∧ first < last ∧
      Frame.elementEnd? ts ts[i]!.line first [close] = some last := by
  unfold Frame.Logical.Static.Elements.read at ok
  obtain ⟨⟨rows,c⟩,hr,ho⟩ := (bind_result ..).mp ok
  dsimp only at ho
  split at ho <;> try contradiction
  rename_i arrow
  split at ho <;> try contradiction
  rename_i stop he
  split at ho <;> try contradiction
  rename_i nonempty
  cases ho
  refine ⟨c,Family.header_iff.mp (finish_iff.mp hr),?_,rfl,nonempty,he⟩
  exact (by simpa using arrow : _ ∧ _).1

def item (site : Site) (out body : List Token) : List Token :=
  out ++ (if out.isEmpty then [] else [site.token ","]) ++ [site.token "("] ++ body ++ [site.token ")"]

inductive Items (p : Pattern) : List (Array String) → List Token → List Token → Prop
  | done : Items p [] out out
  | more (bind : p.Binds row cells) (tail : Items p rows (item p.anchor.toSite out cells.toList) result) :
      Items p (row :: rows) out result

private theorem append (site out cells) :
    (Frame.Logical.Static.Elements.append site out cells).toList = item site out.toList cells.toList := by
  unfold Frame.Logical.Static.Elements.append item
  cases out <;> simp [Array.isEmpty,List.isEmpty_iff] <;> split <;> simp_all [List.append_assoc]

private theorem ordered (p : Pattern) (rows : List (Array String)) (acc : Array Token) :
    Items p rows acc.toList (rows.foldl (fun out row =>
      Frame.Logical.Static.Elements.append p.anchor.toSite out
        (Frame.bindRow p.names row p.shift (Frame.rowTemplate p.source))) acc).toList := by
  induction rows generalizing acc with
  | nil => exact .done
  | cons row more ih =>
    rw [List.foldl_cons]
    refine .more (Template.row_iff.mp rfl) ?_
    rw [←append]
    exact ih _

theorem emission (head : Token) (f : Frame.Family) (source : Array Token) :
    Items ⟨source,head,head,0,f.names,false⟩ f.rows.toList [] (emit head.toSite f source).toList := by
  simpa only [emit,←Array.foldl_toList,Array.toList_empty] using
    ordered ⟨source,head,head,0,f.names,false⟩ f.rows.toList #[]

theorem Items.sites (h : Items p rows acc out) (prior : Traced p.origins acc) : Traced p.origins out := by
  have mark (text : String) : Traced p.origins [p.anchor.toSite.token text] :=
    Traced.cons ⟨_,.head _,rfl,rfl,Nat.le_refl _,.inr rfl⟩ (by simp [Traced])
  induction h with
  | done => exact prior
  | more bind _ ih =>
    apply ih
    unfold item
    split
    · exact (((prior.append (by simp [Traced])).append (mark "(")).append bind.traced).append (mark ")")
    · exact (((prior.append (mark ",")).append (mark "(")).append bind.traced).append (mark ")")

private theorem emitted {ts : Array Token} (live : i+1 < ts.size) :
    Traced ts.toList (emit ts[i].toSite f (ts.extract first stop)).toList := by
  have part : Traced ts.toList (ts.extract first stop).toList := by
    intro t mem
    obtain ⟨j,inside,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
    rw [Array.getElem_extract] at eq
    rw [←eq]
    exact ⟨_,Array.mem_toList_iff.mpr (Array.getElem_mem _),.refl⟩
  have keep : Origin ts.toList ts[i] := ⟨_,Array.mem_toList_iff.mpr (Array.getElem_mem _),.refl⟩
  exact (Traced.cons keep part).trans ((emission ..).sites (by simp [Traced]))

private theorem copied {ts : Array Token} (live : 0 < ts.size) (i : Nat) (acc : Expanded)
    (prior : Traced ts.toList acc.tokens.toList)
    (ok : Frame.Logical.Static.Elements.walk codes path ts i acc = .ok result) :
    Traced ts.toList result.tokens.toList ∧ result.tokens.back? = ts.back? := by
  rw [Frame.Logical.Static.Elements.walk] at ok
  split at ok
  · rename_i h
    split at ok
    · have keep : Origin ts.toList ts[i] := ⟨_,Array.mem_toList_iff.mpr (Array.getElem_mem _),.refl⟩
      apply copied live (i+1) _ _ ok
      rw [Array.push_toList]
      exact prior.append (by simpa [Traced] using keep)
    · obtain ⟨⟨f,first,stop⟩,_,eq⟩ := (bind_result ..).mp ok
      apply copied live (max (i+1) stop) _ _ eq
      simpa [Expanded.merge] using prior.append (emitted (f:=f) (first:=first) (stop:=stop) h)
  · cases ok
    exact Traced.finish live prior
termination_by ts.size-i
decreasing_by all_goals omega

theorem sites {w : Expanded} (ok : Frame.Logical.Static.Elements.expand codes path w = .ok out) :
    Traced w.tokens.toList out.tokens.toList ∧ out.tokens.back? = w.tokens.back? := by
  unfold Frame.Logical.Static.Elements.expand at ok
  split at ok
  · rename_i h
    apply copied _ 0 _ (by simp [Traced]) ok
    apply Nat.pos_of_ne_zero
    intro empty
    have e : w.tokens = #[] := Array.size_eq_zero_iff.mp (by omega)
    simp [e] at h
  · cases ok
    exact ⟨.refl,rfl⟩

theorem prepare_eq (codes path ts) :
    Frame.Logical.Static.prepare codes path ts =
      (Frame.Logical.Static.expandWithQueries codes path ts >>= Frame.Logical.Static.Elements.expand codes path) := by
  unfold Frame.Logical.Static.prepare
  rw [Frame.Logical.Static.expandWithQueries.eq_1]
  split
  · rfl
  · rename_i h
    change .ok _ = Frame.Logical.Static.Elements.expand codes path {tokens:=ts}
    simp [Frame.Logical.Static.Elements.expand,h]

private theorem read (term : EndMarker ts) :
    Result path (Frame.Logical.Static.Elements.read codes path ts i close) := by
  let s : Cursor := {path,tokens:=ts,pos:=i}
  unfold Frame.Logical.Static.Elements.read
  apply Total.Result.bind (Total.Result.finish (Family.ends (some codes) false (base:=s) term).start)
  rintro ⟨_,_⟩ _
  dsimp only
  repeat' first | split | apply Total.Result.syntaxError | trivial

private theorem walk (term : EndMarker ts) (i : Nat) (acc : Expanded) :
    Result path (Frame.Logical.Static.Elements.walk codes path ts i acc) := by
  rw [Frame.Logical.Static.Elements.walk]
  split
  · split
    · exact walk term (i+1) _
    · apply (read term).bind
      rintro ⟨_,_,stop⟩ _
      exact walk term (max (i+1) stop) _
  · trivial
termination_by ts.size-i
decreasing_by all_goals omega

theorem prepared (term : EndMarker ts) : Result path (Frame.Logical.Static.prepare codes path ts) := by
  rw [prepare_eq]
  have ok := outcomes (codes:=codes) (path:=path) term
  unfold Frame.Logical.expandStatic Frame.Logical.Static.expand at ok
  cases h : Frame.Logical.Static.expandWithQueries codes path ts with
  | error msg => rw [h] at ok; exact ok
  | ok w =>
    have e : Frame.Logical.expandStatic codes path ts = .ok w.tokens := by
      unfold Frame.Logical.expandStatic Frame.Logical.Static.expand
      rw [h]; rfl
    have marker : EndMarker w.tokens := by
      unfold EndMarker
      rw [(expand_iff.mp e).terminal]
      exact term
    change Result path (Frame.Logical.Static.Elements.expand codes path w)
    unfold Frame.Logical.Static.Elements.expand
    split
    · exact walk marker 0 _
    · trivial

end ViveProofs.Parser.Layout.Static.Elements
