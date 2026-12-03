-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Modules.Imports
import ViveProofs.Grammar.Lexer.Place

/-! One source order for both kinds of declarations. The published
    values and retained place entries are its two projections. Their
    names are claimed together, beginning with the built-in Bool. -/
namespace ViveProofs.Parser.Modules
open Vive.Surface (Cursor Token Decl ModuleRole)
open Vive.Surface.Frame (Entry Pending placeDeclaration)
open Vive.Surface.Parser (itemStep readItems)
open Frames.Entries (Batch)
open Declarations (Series Updates Claims completeBodies item_iff item_complete namesOf)
open Std (HashSet)

def place (mixed scalar : Bool) (s : Cursor) := mixed = true ∧ Grammar.Lexer.Place s.tokens s.pos scalar

inductive Item (file : Option String) (path : String) (role : ModuleRole) (mixed scalar : Bool)
    (s : Cursor) : Event Decl → Cursor → Prop
  | value (ordinary : ¬place mixed scalar s) (read : Declarations.Item completeBodies path role s d t) :
      Item file path role mixed scalar s ⟨some d,[]⟩ t
  | entries (physical : place mixed scalar s) (read : Batch file true s xs t) :
      Item file path role mixed scalar s ⟨none,xs⟩ t

theorem Item.span (h : Item file path role mixed scalar s event t) (ok : Context s) : Span s t := by
  cases h with
  | value _ read => exact read.completeSpan ok.ordinary ok.marked
  | entries _ read => exact read.span

def names (event : Event Decl) := event.value.elim [] namesOf ++ placeNames event.entries

def allNames (events : List (Event Decl)) := events.flatMap names

def Distinct (events : List (Event Decl)) := ("Bool" :: allNames events).Nodup

abbrev State := Pending × HashSet String

def update (before : State) (event : Event Decl) (after : State) :=
  publish before.1 event after.1 ∧ Claims before.2 (names event) after.2

theorem update_iff : Updates update a xs b ↔ a.1.addEntries (places xs) = b.1 ∧ Claims a.2 (allNames xs) b.2 := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨rfl,.nil⟩
    | @cons st x mid xs fin head _ ih =>
      obtain ⟨p,claim⟩ := head
      refine ⟨?_,claim.append ih.2⟩
      change st.1.addEntries (x.entries ++ places xs) = _
      rw [Frames.Entries.add_append,p,ih.1]
  · rintro ⟨out,ok⟩
    induction xs generalizing a with
    | nil => cases a; cases b; cases ok; cases out; exact .nil
    | cons x xs ih =>
      obtain ⟨mid,head,rest⟩ := ok.split
      change a.1.addEntries (x.entries ++ places xs) = _ at out
      rw [Frames.Entries.add_append] at out
      exact Updates.cons (mid := (a.1.addEntries x.entries,mid)) ⟨rfl,head⟩ (ih out rest)

theorem distinct_iff : (∃ used, Claims {"Bool"} (allNames xs) used) ↔ Distinct xs := by
  rw [Distinct,←Declarations.empty_claims]
  constructor
  · rintro ⟨_,h⟩; exact ⟨_,.cons (by simp) h⟩
  · rintro ⟨_,h⟩; cases h with | cons _ rest => exact ⟨_,rest⟩

private theorem itemExpanded (ok : Ready file p s) :
    Reads (itemStep path role mixed scalar (p,seen)) s (v,q,used) t ↔
      (place mixed scalar s ∧ ∃ xs, Batch file true s xs t ∧ v = none ∧
        p.addEntries xs = q ∧ Claims seen (placeNames xs) used) ∨
      (¬place mixed scalar s ∧ ∃ d, Declarations.Item completeBodies path role s d t ∧
        v = some d ∧ p = q ∧ Claims seen (namesOf d) used) := by
  simp [itemStep,place,←Grammar.Lexer.placeDeclaration_iff,reads_ite,Prod.exists,place_iff ok.2.marked,ok.1,item_iff,
    item_complete ok.2.ordinary ok.2.marked,and_assoc,exists_and_left]
  constructor
  · rintro (⟨yes,here,⟨_,tree,out,claim⟩,rfl⟩ | ⟨no,_,read,_,claim,rfl,out,rfl⟩)
    · exact .inl ⟨yes,here,_,tree,rfl,out,claim⟩
    · exact .inr ⟨no,_,read,rfl,out,claim⟩
  · rintro (⟨yes,here,_,tree,rfl,out,claim⟩ | ⟨no,_,read,rfl,out,claim⟩)
    · exact .inl ⟨yes,here,⟨_,tree,out,claim⟩,rfl⟩
    · exact .inr ⟨no,_,read,_,claim,rfl,out,rfl⟩

theorem itemStep_iff (ok : Ready file a.1 s) : Reads (itemStep path role mixed scalar a) s (v,b) t ↔
    ∃ event, Item file path role mixed scalar s event t ∧ event.value = v ∧ update a event b := by
  obtain ⟨p,seen⟩ := a
  obtain ⟨q,used⟩ := b
  rw [itemExpanded ok]
  constructor
  · rintro (⟨yes,_,read,rfl,out,claims⟩ | ⟨no,_,read,rfl,out,claims⟩)
    · exact ⟨_,.entries yes read,rfl,out,claims⟩
    · exact ⟨_,.value no read,rfl,out,by simpa [names,placeNames] using claims⟩
  · rintro ⟨_,event,rfl,out,claims⟩
    cases event with
    | entries yes read => exact .inl ⟨yes,_,read,rfl,out,claims⟩
    | value no read => exact .inr ⟨no,_,read,rfl,out,by simpa [names,placeNames] using claims⟩

private theorem itemInterpretation : Interpretation (fun s => (token s).text != "<eof>") (itemStep path role mixed scalar)
    (fun q => Ready file q.1) (Item file path role mixed scalar) Event.value update := by
  constructor
  · intro _ _ _ _ _ ok _
    exact itemStep_iff ok
  · rintro a s x b t ready read ⟨eq,_⟩
    have next := ready.2.next (read.span ready.2)
    rw [←eq]
    exact ⟨(Frames.Entries.files ..).1.trans ready.1,next⟩

abbrev Items file path role mixed scalar := Series (fun s => (token s).text ≠ "<eof>") (Item file path role mixed scalar)

def scalarRecords (ts : Array Token) := ts.any (fun t => ["domain","sum"].contains t.text)

def Defined (file : Option String) (path : String) (role : ModuleRole) (mixed : Bool)
    (initial : Pending) (s : Cursor) (ds : Array Decl) (final : Pending) (t : Cursor) :=
  ∃ events, Items file path role mixed (scalarRecords s.tokens) s events t ∧ values events = ds.toList ∧
    initial.addEntries (places events) = final ∧ Distinct events

theorem defined_iff (ok : Ready file p s) : Reads (readItems path role mixed p) s (ds,q) t ↔
    Defined file path role mixed p s ds q t := by
  have read := itemInterpretation (file := file) (path := path) (role := role) (mixed := mixed)
    (scalar := scalarRecords s.tokens)
  have trace (us) := trace_iff (a := (p,({"Bool"} : HashSet String))) (out := ds) (b := (q,us)) (s := s) (t := t)
    (more := (·.text != "<eof>")) read ok
  simp [readItems,Prod.exists,and_assoc,exists_and_left]
  unfold scalarRecords at trace
  simp at trace
  simp only [trace,update_iff]
  unfold Defined Items values scalarRecords
  simp
  constructor
  · rintro ⟨_,_,tree,values,out,claims⟩
    exact ⟨_,tree,values,out,distinct_iff.mp ⟨_,claims⟩⟩
  · rintro ⟨_,tree,values,out,unique⟩
    obtain ⟨_,claims⟩ := distinct_iff.mpr unique
    exact ⟨_,_,tree,values,out,claims⟩

theorem Items.span (h : Items file path role mixed scalar s xs t) (ok : Context s) : Span s t := by
  induction h with
  | stop => exact .refl
  | next _ read _ ih =>
    have span := read.span ok
    exact span.trans (ih (ok.next span))

theorem Defined.span (h : Defined file path role mixed initial s ds final t) (ok : Context s) : Span s t := by
  obtain ⟨_,rows,_⟩ := h
  exact rows.span ok

end ViveProofs.Parser.Modules
