-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Trace
import ViveProofs.Parser.Layout.Static.Diagnostic

/-! A selected element is one substituted expression per source row.
    The usual expression reader interprets each resulting operand. -/
namespace ViveProofs.Parser.Layout.Static.Elements
open Vive.Surface
open Frame.Logical.Static.Elements (emit)

theorem selection (ok : Frame.Logical.Static.Elements.read codes path ts i close = .ok (f,first,last)) :
    ∃ c, Family.Header (some codes) {path,tokens:=ts,pos:=i} f c ∧
      ts[c.pos]!.text = "=>" ∧ first = c.pos+1 ∧ first < last ∧
      Frame.elementEnd? ts first [close] = some last := by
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
  exact beq_iff_eq.mp arrow

def item (opening : Token) (out body : List Token) : List Token :=
  if opening.isDelimiter && Vive.Surface.Column.simple body.toArray then out ++ body else
  out ++ (if out.isEmpty || opening.isDelimiter then [] else [opening.toSite.token ","]) ++ [opening] ++ body ++ [opening.toSite.token ")"]

inductive Items (p : Pattern) : List (Array String × Nat) → List Token → List Token → Prop
  | done : Items p [] out out
  | more (bind : p.Binds row cells) (tail : Items p rows (item p.anchor out cells.toList) result) :
      Items p (row :: rows) out result

private theorem append (site out cells) :
    (Frame.Logical.Static.Elements.append site out cells).toList = item site out.toList cells.toList := by
  unfold Frame.Logical.Static.Elements.append item
  simp only [Array.toArray_toList]
  split
  · simp
  cases out <;> simp [Array.isEmpty,List.isEmpty_iff] <;> split <;> simp_all [List.append_assoc]

private theorem ordered (p : Pattern) (rows : List (Array String × Nat)) (acc : Array Token) :
    Items p rows acc.toList (rows.foldl (fun out row =>
      Frame.Logical.Static.Elements.append p.anchor out
        (Frame.bindRow p.selection row (Frame.RowBinding.dedent (Frame.rowTemplate p.source) p.shift) p.sources)) acc).toList := by
  induction rows generalizing acc with
  | nil => exact .done
  | cons row more ih =>
    rw [List.foldl_cons]
    refine .more (Template.row_iff.mp rfl) ?_
    rw [←append]
    exact ih _

theorem emission (head : Token) (f : Frame.Family) (source : Array Token) :
    Items ⟨source,head,head,0,f,false,sources⟩ f.rows.zipIdx.toList [] (emit head f source sources).toList := by
  simpa only [emit,Vive.Analysis.Indexed.foldlArray,Vive.Analysis.Indexed.foldlArrayM,←List.foldl_eq_foldlM,Array.toList_zipIdx,Array.toList_empty] using
    ordered ⟨source,head,head,0,f,false,sources⟩ f.rows.zipIdx.toList #[]

theorem Items.sites (h : Items p rows acc out) (prior : Traced p.origins acc) : Traced p.origins out := by
  have mark (text : String) : Traced p.origins [p.anchor.toSite.token text] :=
    Traced.cons ⟨_,.head _,rfl,rfl,Nat.le_refl _,.inr rfl⟩ (by simp [Traced])
  have opening : Traced p.origins [p.anchor] := Traced.cons ⟨_,.head _,.refl⟩ (by simp [Traced])
  induction h with
  | done => exact prior
  | more bind _ ih =>
    apply ih
    unfold item
    split
    · exact prior.append bind.traced
    split
    · exact (((prior.append (by simp [Traced])).append opening).append bind.traced).append (mark ")")
    · exact (((prior.append (mark ",")).append opening).append bind.traced).append (mark ")")

private theorem emitted {ts : Array Token} (live : i < ts.size) (column : Bool) :
    let opening := if column then ts[i].toSite.delimiter "(" else ts[i].toSite.token "("
    Traced ts.toList (emit opening f (ts.extract first stop) sources).toList := by
  intro opening
  have part : Traced ts.toList (ts.extract first stop).toList := by
    intro t mem
    obtain ⟨j,inside,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
    rw [Array.getElem_extract] at eq
    rw [←eq]
    exact ⟨_,Array.mem_toList_iff.mpr (Array.getElem_mem _),.refl⟩
  have keep : Origin ts.toList opening := by
    refine ⟨ts[i],Array.mem_toList_iff.mpr (Array.getElem_mem _),?_⟩
    cases column <;> exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
  exact (Traced.cons keep part).trans ((emission ..).sites (by simp [Traced]))

private theorem copied {ts : Array Token} (i : Nat) (acc : Array Token)
    (prior : Traced ts.toList acc.toList)
    (ok : Frame.Logical.Static.Elements.walk codes path ts i acc = .ok result) :
    Traced ts.toList result.toList := by
  rw [Frame.Logical.Static.Elements.walk] at ok
  split at ok
  · rename_i h
    split at ok
    · have keep : Origin ts.toList ts[i] := ⟨_,Array.mem_toList_iff.mpr (Array.getElem_mem _),.refl⟩
      apply copied (i+1) _ _ ok
      rw [Array.push_toList]
      exact prior.append (by simpa [Traced] using keep)
    · rename_i close _
      obtain ⟨⟨f,first,stop⟩,_,eq⟩ := (bind_result ..).mp ok
      dsimp only at eq
      split at eq <;> try contradiction
      apply copied (max (i+1) stop) _ _ eq
      let column := close == "]" && Column.selected ts i
      have mark : Origin ts.toList (if column then ts[i].toSite.delimiter "[" else ts[i]) := by
        refine ⟨ts[i],Array.mem_toList_iff.mpr (Array.getElem_mem _),?_⟩
        split
        · exact ⟨rfl,rfl,Nat.le_refl _,.inr rfl⟩
        · exact .refl
      rw [Array.toList_append,Array.push_toList]
      exact (prior.append (Traced.cons mark (by simp [Traced]))).append (emitted h column)
  · cases ok
    exact prior
termination_by ts.size-i
decreasing_by all_goals omega

private theorem layered (ok : Frame.Logical.Static.Elements.layers codes path depth ts = .ok out) :
    Traced ts.toList out.toList := by
  induction depth generalizing ts with
  | zero => cases ok; exact .refl
  | succ n ih =>
    rw [Frame.Logical.Static.Elements.layers] at ok
    split at ok
    · rename_i seen
      have live : 0 < ts.size := by
        apply Nat.pos_of_ne_zero
        intro h
        have e : ts = #[] := Array.size_eq_zero_iff.mp h
        rw [e,Frame.Logical.Static.Elements.pending] at seen
        simp at seen
      have last : ts.size-1 < ts.size := by omega
      have raw : ts.back! ∈ ts.toList := by
        rw [Array.back!,getElem!_pos ts (ts.size-1) last,Array.mem_toList_iff]
        exact Array.getElem_mem last
      have mark : Origin ts.toList (ts.back!.toSite.token "<eof>") :=
        ⟨_,raw,rfl,rfl,Nat.le_refl _,.inr rfl⟩
      have keep : Traced ts.toList (ts.push (ts.back!.toSite.token "<eof>")).toList := by
        rw [Array.push_toList]
        exact Traced.refl.append (Traced.cons mark (by simp [Traced]))
      obtain ⟨next,pass,rest⟩ := (bind_result ..).mp ok
      exact (keep.trans (copied _ _ (by simp [Traced]) pass)).trans (ih rest)
    · cases ok; exact .refl

theorem sites (ok : Frame.Logical.Static.Elements.row codes path ts = .ok out) :
    Traced ts.toList out.toList := layered ok

private theorem read (term : EndMarker ts) :
    Result path (Frame.Logical.Static.Elements.read codes path ts i close) := by
  let s : Cursor := {path,tokens:=ts,pos:=i}
  unfold Frame.Logical.Static.Elements.read
  apply Total.Result.bind (Total.Result.finish (Family.ends (some codes) false (base:=s) term).start)
  rintro ⟨_,_⟩ _
  dsimp only
  repeat' first | split | apply Total.Result.syntaxError | trivial

private theorem walk (term : EndMarker ts) (i : Nat) (acc : Array Token) :
    Result path (Frame.Logical.Static.Elements.walk codes path ts i acc) := by
  rw [Frame.Logical.Static.Elements.walk]
  split
  · split
    · exact walk term (i+1) _
    · apply (read term).bind
      rintro ⟨_,_,stop⟩ _
      dsimp only
      split
      · apply Total.Result.syntaxError
      · exact walk term (max (i+1) stop) _
  · trivial
termination_by ts.size-i
decreasing_by all_goals omega

private theorem layers (codes path n ts) : Result path (Frame.Logical.Static.Elements.layers codes path n ts) := by
  induction n generalizing ts with
  | zero => trivial
  | succ n ih =>
    rw [Frame.Logical.Static.Elements.layers]
    split
    · apply (walk (by simp [EndMarker,Site.token]) _ _).bind
      exact fun next _ => ih next
    · trivial

theorem outcomes (codes path ts) : Result path (Frame.Logical.Static.Elements.row codes path ts) :=
  layers ..

end ViveProofs.Parser.Layout.Static.Elements
