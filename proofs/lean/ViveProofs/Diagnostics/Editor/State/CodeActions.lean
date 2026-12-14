-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Responses

/-! A call-mode correction checks and returns a single edit of one open revision. -/
namespace ViveProofs.Diagnostics.Editor.State
open Vive.Editor
open Returned
open Lean (Json toJson)
open Lean.Lsp (Range TextDocumentIdentifier TextEdit VersionedTextDocumentIdentifier)

/-- A single versioned correction of the open file's active diagnostic.
    The checked overlay returns in the state used to send the reply. -/
structure QuickFix (s : Server) (params actions : Json) (checked : IO.RealWorld) where
  arg : TextDocumentIdentifier
  file : OpenFile
  request : params.getObjValAs? TextDocumentIdentifier "textDocument" = .ok arg
  current : s.findDoc arg.uri = .ok file
  issue : Json
  diagnostic : file.diagnostic = some (file.uri,issue)
  code : (issue.getObjValAs? String "code").toOption = some "S_CALL"
  site : Range
  span : issue.getObjValAs? Range "range" = .ok site
  range : Range
  selected : params.getObjValAs? Range "range" = .ok range
  overlap : contains site range.start || contains range site.start
  mode : String
  permitted : mode ∈ ["edit","move",""]
  edit : TextEdit
  marked : Bool
  changesMode :
    let map := file.index.doc.map
    let token := map.source.extract (Document.offset map site.start) (Document.offset map site.end)
    (marked → token = "edit" ∨ token = "move") ∧ mode ≠ (if marked then token else "")
  replacement :
    let map := file.index.doc.map
    let stop := Document.offset map site.end
    let finish := if !marked then site.start
      else if mode.isEmpty && map.source.get stop == ' ' then map.position (map.source.next stop)
      else site.end
    edit = { range := ⟨site.start,finish⟩, newText := if marked then mode else mode ++ " " }
  title : String
  start : IO.RealWorld
  middle : IO.RealWorld
  project : Option Project
  index : Index
  validated :
    let doc := file.index.doc
    let map := Document.applyChange doc.map (.rangeChange edit.range edit.newText)
    let files := s.texts.insert doc.path map.source
    Returned (s.project.mapM (·.refresh files (some doc.path))) start project middle ∧
      Returned (validate (Document.ofMap doc.path map) files {s with project}) middle index checked
  admitted : index.error = none
  reply :
    let id : VersionedTextDocumentIdentifier := ⟨file.uri,some file.version⟩
    let change := Json.mkObj [("textDocument",toJson id),("edits",toJson #[edit])]
    let workspace := Json.mkObj [("documentChanges",toJson #[change])]
    actions = .arr #[Json.mkObj [
      ("title",toJson title),("kind","quickfix"),("diagnostics",.arr #[issue]),("edit",workspace)]]

theorem QuickFix.document (fix : QuickFix s params actions t) :
    fix.arg.uri = fix.file.uri ∧
      fix.index.doc = Document.ofMap fix.file.index.doc.path
        (Document.applyChange fix.file.index.doc.map (.rangeChange fix.edit.range fix.edit.newText)) :=
  ⟨(findDoc fix.current).1.symm,validation fix.validated.2⟩

private theorem marker (token : String) (operand : Bool) :
    (Vive.Surface.transferWord token && operand) → token = "edit" ∨ token = "move" := by
  intro h
  simpa only [Vive.Surface.transferWord,Bool.or_eq_true,beq_iff_eq] using (Bool.and_eq_true_iff.mp h).1

private theorem branch {test : Prop} [Decidable test] {yes no : IO α}
    (h : Returned (if test then yes else no) u x v) :
    Returned yes u x v ∨ (¬test ∧ Returned no u x v) := by
  split at h
  · exact .inl h
  · exact .inr ⟨by assumption,h⟩

/-- A completed server response is an error, an empty list or one
    correction validated against the open buffers. -/
theorem codeAction {s : Server} (run : Returned (s.respond out rid "textDocument/codeAction" params) u () v) :
    (∃ why t, Returned (invalid out rid why) t () v) ∨
    ∃ actions t, Returned (answer out rid actions) t () v ∧
      (actions = .arr #[] ∨ Nonempty (QuickFix s (toJson params) actions t)) := by
  simp only [Server.respond] at run
  rcases caught run with success | ⟨e,t,send⟩
  case inr => exact .inl ⟨e.toString,t,send⟩
  obtain ⟨actions,t,query,send⟩ := then_.mp success
  refine .inr ⟨actions,t,send,?_⟩
  obtain ⟨arg,req,query⟩ := before.mp query
  obtain ⟨file,current,query⟩ := before.mp query
  obtain ⟨range,selection,query⟩ := before.mp query
  obtain ⟨context,_,query⟩ := before.mp query
  obtain ⟨kinds,_,query⟩ := before.mp query
  simp only [proceed] at query
  split at query
  · exact .inl (given.mp query).1.symm
  split at query <;> try exact .inl (given.mp query).1.symm
  rename_i uri issue local_
  split at query <;> try exact .inl (given.mp query).1.symm
  rename_i atSite
  simp only [Bool.and_eq_true,beq_iff_eq] at atSite
  have same := atSite.1
  subst uri
  obtain ⟨site,span,query⟩ := before.mp query
  split at query <;> try exact .inl (given.mp query).1.symm
  rename_i overlap
  obtain ⟨r,_,walk,deliver⟩ := then_.mp query
  have choices := loop_world walk
    (fun x state => ∀ j, x.fst = some j → Nonempty (QuickFix s (toJson params) j state))
    (by simp)
    (by
      intro mode mem prev first step last _ attempt
      rcases branch attempt with attempt | ⟨changed,attempt⟩
      · cases (given.mp attempt).1
        simp
      · obtain ⟨result,_,checked,post⟩ := then_.mp attempt
        cases result with
        | error _ =>
          cases (given.mp post).1
          simp
        | ok workspace =>
          obtain ⟨project,middle,refresh,rest⟩ := then_.mp checked
          obtain ⟨index,final_,inspected,rest⟩ := then_.mp rest
          simp only [proceed] at rest
          cases ready : index.error <;> simp only [ready,given] at rest
          · cases Except.ok.inj rest.1
            cases rest.2
            obtain ⟨rfl,rfl⟩ := given.mp post
            intro response equal
            cases Option.some.inj equal
            exact ⟨{
              arg, file, request := req, current, issue, diagnostic := local_, code := atSite.2,
              site, span, range, selected := selection, overlap, mode, permitted := mem,
              edit := _, marked := _, changesMode := ⟨marker _ _,mt beq_iff_eq.mpr changed⟩,
              replacement := rfl, title := _, start := first, middle, project, index,
              validated := ⟨refresh,inspected⟩, admitted := ready, reply := rfl }⟩
          · cases rest.1)
  cases got : r.fst <;> simp only [got,given] at deliver
  · exact .inl deliver.1.symm
  · obtain ⟨rfl,rfl⟩ := deliver
    exact .inr (choices _ got)

end ViveProofs.Diagnostics.Editor.State
