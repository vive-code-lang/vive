-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Binding
import ViveProofs.Parser.Layout.Separators
import ViveProofs.Parser.Layout.Template.Paths
import ViveProofs.Parser.Total
import ViveProofs.Parser.Total.Result

/-! The captured expression excludes the end marker. Each subexpression
    therefore supplies a terminated input to the ordinary value reader. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Frame.CodeColumns (unsignedCell)
open Frame.StaticWord (value binder lineEnd)
open Total (Result After)
open scoped Total

def Plain (ts : Array Token) := ∀ i, (h : i < ts.size) → ts[i].text ≠ "<eof>"

private theorem Plain.part (h : Plain ts) (a b) : Plain (ts.extract a b) := by
  intro i live
  rw [Array.getElem_extract]
  apply h

private theorem Line.plain (h : Line ts n start stop) : Plain (ts.extract start stop) := by
  intro i live
  rw [Array.getElem_extract]
  simp only [Array.size_extract] at live
  obtain ⟨fit,valid⟩ := h.each (k:=start+i) (by omega) (by omega)
  simpa [getElem!_pos ts (start+i) fit] using valid

private theorem Plain.terminal (h : Plain ts) (site : Site) : Terminal (ts.push (site.token "<eof>")) := by
  refine ⟨by simp [Site.token],?_⟩
  intro t i hit
  rw [Array.getElem?_push] at hit
  split at hit
  · cases hit; simp_all [Site.token]
  · obtain ⟨live,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
    simp [h i live]; omega

private theorem Plain.arguments (h : Plain ts) : Plain (Frame.StaticWord.arguments ts) := by
  unfold Frame.StaticWord.arguments
  split <;> try exact h
  intro i hi
  have hit := Array.mem_toList_iff.mpr (Array.getElem_mem (xs:=Frame.Logical.markedInputs ts) hi)
  rcases (Separators.marked ts).member hit with original | ⟨_,_,word,mode,eq⟩
  · obtain ⟨j,live,read⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp original)
    rw [←read]; exact h j live
  · rw [←eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mode
    rcases mode with rfl | rfl | rfl <;> simp [Site.token]

private theorem termResult (h : Plain ts) (site : Site) :
    Result path (Pass.finish (expression <* expect "<eof>") (input books path ts site)) := by
  let s := input books path ts site
  have source : Total.Input s := ⟨h.arguments.terminal _,by simp [s,input,Cursor.hasPlace]⟩
  have term := source.readers.value 1 (by decide)
  have read : After s (expression <* expect "<eof>") := by
    change After s (expression >>= fun e => expect "<eof>" >>= fun _ => pure e)
    resolve After.expect
  exact Result.finish read.start

private theorem valueResult (h : Plain ts) (site) : Result path (value books path ts site) := by
  apply (termResult h site).bind
  rintro ⟨e,_⟩ _
  dsimp only
  cases Frame.StaticWord.isBoolean (Frame.StaticWord.selections e)
  · exact Result.syntaxError _ _
  · exact (evalResult ..).bind (by intros; trivial)

private theorem Plain.push (h : Plain ts) (good : t.text ≠ "<eof>") : Plain (ts.push t) := by
  intro i live
  rw [Array.getElem_push]
  split
  · rename_i hi; exact h i hi
  · exact good

private theorem Plain.separated (h : Plain ts) (marks i) (acc : Plain out) : Plain (separated ts marks i out) := by
  rw [Static.separated]
  split
  · rename_i live
    apply Plain.separated h
    apply Plain.push _ (h _ live)
    split
    · exact acc.push (by decide : "," ≠ "<eof>")
    · exact acc
  · exact acc
termination_by ts.size-i

private theorem Plain.punctuated (h : Plain ts) (site) : Plain (punctuated ts site) := by
  simp only [Static.punctuated]
  split
  · exact h.separated _ _ (by intro i live; simp at live)
  · exact h

private def Clean (xs : List Token) := ∀ t ∈ xs, t.text ≠ "<eof>"

private theorem digits (n : Nat) : toString n ≠ "<eof>" := by
  intro eq
  have digit := (Wire.Numeral.rendered n).digits '<' (by rw [eq]; decide)
  contradiction

private theorem items (xs : List Nat) : "<eof>" ∉ List.intersperse "," (xs.map toString) := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    cases tail <;> simp [List.intersperse,Ne.symm (digits x)] at ih ⊢
    exact ih

private theorem membership (g : Frame.CodeGroup) (s : Site) : Clean (g.membership s).toList := by
  have safe : "<eof>" ∉ Frame.CodeGroup.testWords g.members := by
    unfold Frame.CodeGroup.testWords
    dsimp only
    split
    · simp [Ne.symm (digits _)]
    · simpa [Function.comp_def] using items (g.members.toList.map Prod.snd)
  intro token hit eq
  simp only [Frame.CodeGroup.membership,g.test.get.property,Array.toList_map,List.toList_toArray,List.mem_map] at hit
  obtain ⟨word,mem,rfl⟩ := hit
  exact safe ((show word = "<eof>" from eq) ▸ mem)

private def CheckedTokens (path : String) : Except String (List Token) → Prop
  | .error msg => Total.Diagnostic path msg
  | .ok ts => Clean ts

private theorem columnWord (col : ColumnName) (site : Site) : (col.token site).text ≠ "<eof>" := by
  intro h
  have first := congrArg String.toList h
  simp [ColumnName.token,Site.token] at first

private theorem fragment (scope codes path pre t f m read) :
    CheckedTokens path (Codes.fragment scope path pre t f m read (some (unsignedCell codes))) := by
  unfold Codes.fragment
  split
  · cases read <;> try exact Result.syntaxError (α:=List Token) _ _
    by_cases star : m = "*"
    · simp [star,CheckedTokens,Clean,columnWord]
    · simp only [star,↓reduceIte]
      exact Result.syntaxError (α:=List Token) _ _
  · split
    · simp [CheckedTokens,Clean]
    split
    · cases read with
      | column _ => simp [CheckedTokens,Clean,columnWord]
      | count => simp [CheckedTokens,Clean,Codes.token,digits]
      | ordinal | mask =>
        dsimp only
        split
        · exact membership _ _
        · exact Result.syntaxError (α:=List Token) _ _
    split
    · exact Result.syntaxError (α:=List Token) _ _
    rename_i group _ _ _ i _
    cases read with
    | ordinal | count => simp [CheckedTokens,Clean,Codes.token,digits]
    | mask =>
      dsimp only
      split
      · simp [CheckedTokens,Clean,Codes.token,digits]
      · exact Result.syntaxError (α:=List Token) _ _
    | column table =>
      dsimp only
      split
      · exact Result.syntaxError (α:=List Token) _ _
      · rename_i n val
        obtain ⟨_,_,rfl⟩ := column_iff.mp val
        simp [CheckedTokens,Clean,digits]

private theorem checkedTokens (h : Codes.RewriteCells (some (unsignedCell codes)) codes path sub pre src r) :
    Clean pre → Clean src → CheckedTokens path r := by
  induction h with
  | done => exact fun clean _ => clean
  | plain _ _ ih =>
    intro clean src
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp src
    exact ih (List.forall_mem_append.mpr ⟨clean,by simpa using first⟩) tail
  | named _ hit _ ih =>
    intro clean src
    have cells := hit ▸ fragment _ codes path _ _ _ _ _
    exact ih (List.forall_mem_append.mpr ⟨clean,cells⟩)
      (fun t m => src t (List.mem_cons_of_mem _ (List.mem_of_mem_drop m)))
  | invalid _ bad =>
    intros
    rw [←bad]
    exact fragment ..

private theorem Plain.clean (h : Plain ts) : Clean ts.toList := by
  intro t hit
  obtain ⟨i,live,rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hit)
  exact h i live

private theorem Clean.plain (h : Clean ts.toList) : Plain ts :=
  fun _ live => h _ (Array.mem_toList_iff.mpr (Array.getElem_mem live))

private theorem located (r : Except Frame.Logical.CodeScope.Issue α) :
    Result path (Frame.Logical.CodeScope.atPath path r) := by
  cases r with
  | ok _ => trivial
  | error issue => cases issue; exact Result.syntaxError _ _

theorem namedResult (books path site) (h : Plain ts) :
    Result path (Frame.StaticWord.named books path ts site) := by
  unfold Frame.StaticWord.named
  simp only [prepared_eq,pure_bind]
  have raw : Plain (Frame.selectOperands ts) := Clean.plain (Template.Selector.operands h.clean)
  have ok := raw.punctuated site
  split
  · apply (located _).bind
    intro codes _
    have trace := (Codes.resolveWith_iff (path:=path) codes (punctuated (Frame.selectOperands ts) site) (some (unsignedCell codes))).mp rfl
    have sound := checkedTokens trace (by simp [Clean]) ok.clean
    cases hit : codes.resolveWith path (punctuated (Frame.selectOperands ts) site) (some (unsignedCell codes)) with
    | error _ => rw [hit] at sound; exact sound
    | ok words => rw [hit] at sound; exact valueResult (Clean.plain sound) site
  · exact (valueResult ok _).bind (by intros; trivial)

theorem atLineResult (books path ts site start) : Result path (Frame.StaticWord.atLine books path ts site start) := by
  unfold Frame.StaticWord.atLine
  exact (namedResult books path site (lineEnd_iff.mp rfl).plain).bind (by intros; trivial)

private theorem initializerResult (books path site) (h : Plain ts) :
    Result path (Frame.StaticWord.initializer books path ts site) := by
  unfold Frame.StaticWord.initializer
  split
  · split <;> first | trivial | exact Result.syntaxError _ _
  unfold Frame.StaticWord.computed
  split
  · rename_i family operand found
    have plain : Plain operand := by
      have raw : Plain (Frame.selectOperands ts) := Clean.plain (Template.Selector.operands h.clean)
      obtain ⟨_,_,_,c,_,slice⟩ := nameOf_iff.mp found
      split at slice
      · rw [slice]; exact raw.part _ _
      · rw [slice.2]; exact raw.part _ _
    apply (namedResult _ _ _ plain).bind
    intro n _
    apply (located _).bind
    intro g _
    split <;> try exact Result.syntaxError _ _
    split <;> first | trivial | exact Result.syntaxError _ _
  · exact (namedResult _ _ _ h).bind (by intros; trivial)

theorem bindingResult (books path ts i) : Result path (Frame.StaticWord.read books path ts i) := by
  let s : Cursor := {path,tokens:=ts,pos:=Frame.FamilyDirective.binderHead ts i+1}
  have head : After s (Frame.Family.parameter true <* expect ":=") := by
    change After s (Frame.Family.parameter true >>= fun key => expect ":=" >>= fun _ => pure key)
    unfold Frame.Family.parameter Frame.Family.inputLabel readName
    resolve After.expect
  unfold Frame.StaticWord.read
  apply (Result.finish head.start).bind
  rintro ⟨key,t⟩ _
  exact (initializerResult _ _ _ (lineEnd_iff.mp rfl).plain).bind (by intros; trivial)

end ViveProofs.Parser.Layout.Static
