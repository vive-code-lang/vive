-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Retained.Binding
import ViveProofs.Parser.Layout.Retained.Scope
import ViveProofs.Parser.Layout.Retained.Owners
import ViveProofs.CoreSyntax.Logical.Capture
import ViveProofs.CoreSyntax.File.Through

/-! Provenance of the lexical tokens selected by a captured
    header. The declaration, code environment and expansion originate
    in the same snapshot, even for a lifted or projected worker. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Core (Result declaredProc)
open Vive.Core.Result (bind_ok)
open LogicalSource (Header candidate targets)
open Vive.Surface.Package (FramedText)

open Vive.Source.Rows (Row Cursor all indented)
open LogicalSource (row?)

/-- The first row supplies the declaration site. Its last continuation
    supplies the boundary and line number of the indented body. -/
def Input (snapshot : FramedText) (file : String) (line : Nat) (h : Header)
    (tables : Vive.Surface.Frame.Family.Scope) (body : Array Vive.Surface.Token) :=
  ∃ row, row? (all snapshot.text) line = some row ∧ row.number = line ∧
    let last := row.through h.trailing
    CoreSyntax.Logical.Capture snapshot.text last (indented last).1 (indented last).2 ∧
      Body h file (indented last).1 (last.number+1) tables snapshot.sites body

/-- Generic parameters shadow file-level nominal spellings. -/
def headerTypes (snapshot : FramedText) (h : Header) :=
  let sig := h.declaration.procedure.bind fun d => (declaredProc d.name).toOption
  (sig.map (·.params) |>.getD []).foldl Vive.Surface.Frame.TypeNames.erase snapshot.names.types

def headerCodes (env : Vive.Source.FrameInterface) (snapshot : FramedText) (h : Header) :=
  (h.collections env.codes env.shapes (Vive.Surface.Frame.Logical.bodyCalls env.calls snapshot.sites)
    snapshot.names.types (headerTypes snapshot h)).codes

/-- The original logical procedure before any helper selection. -/
structure AtHeader (snapshot : FramedText) (file : String) (codes : Vive.Surface.Frame.Codes)
    (resolve : String → Option String) (line : Nat) (h : Header) (owner : Frame.Source) : Prop where
  ordinary : ¬h.instructions ∧ h.declaration.words.head? ≠ some "extern"
  declaration : owner.declaration = h.declaration
  original : owner.enclosing = none
  unprojected : owner.slice? = none
  names : owner.resolve = resolve
  families : owner.environment.codes = codes
  expansion : owner.expansion = snapshot.expansion
  types : owner.types = headerTypes snapshot h
  imports : owner.imports = imported file snapshot.text line
  source : Input snapshot file line h (h.collections codes owner.environment.shapes owner.environment.calls snapshot.names.types {}) owner.body.tokens
  ambientExits : h.exits (ambient snapshot.text snapshot.sites line) (prefixAt file snapshot.text line) = owner.body.logical
  signature : ∃ d sig, h.declaration.procedure = some d ∧ declaredProc d.name = .ok sig ∧
    owner.params = sig.params ∧ (Flat d.frame → owner.signature = d.frame)

def Selected (file proc : String) (direct : Bool) (owner worker : Frame.Source) :=
  if direct then worker = owner else Helper file proc owner worker

theorem candidate_read (ok : candidate (LogicalSource.prepare schemas environment file captured) proc resolve direct (line,h) = .ok (some authored)) :
    ∃ owner, AtHeader captured file (headerCodes environment captured h) resolve line h owner ∧
      Selected file proc.name direct owner authored := by
  unfold candidate at ok
  dsimp only at ok
  split at ok
  · rename_i decl found
    obtain ⟨sig,read,ok⟩ := bind_ok ok
    split at ok
    · cases ok
    rename_i ordinary
    simp only [Bool.or_eq_true,beq_iff_eq,not_or] at ordinary
    obtain ⟨_,_,ok⟩ := bind_ok ok
    split at ok
    · rename_i row before matched
      obtain ⟨indexed,rfl⟩ := scanned_row_iff.mp matched
      split at ok
      · cases ok
      obtain ⟨_,_,ok⟩ := bind_ok ok
      obtain ⟨scope,readScope,ok⟩ := bind_ok ok
      obtain ⟨tokens,b,ok⟩ := bind_ok ok
      obtain ⟨owner,made,ok⟩ := bind_ok ok
      obtain ⟨arithmetic,prefix_⟩ := preceding_source readScope
      have k := bound made
      have origin : row.number = line ∧ CoreSyntax.File.Authored captured.text row := by
        cases line with
        | zero => cases indexed
        | succ n => exact CoreSyntax.File.lookup indexed
      have span := (CoreSyntax.Logical.indented_iff (origin.2.through h.trailing)).mp rfl
      have types : headerTypes captured h =
          sig.params.foldl Vive.Surface.Frame.TypeNames.erase captured.names.types := by
        simp [headerTypes,found,read,Option.bind,Except.toOption]
      have at_ : AtHeader captured file (headerCodes environment captured h) resolve line h owner :=
        ⟨by simpa using ordinary,k.decl,k.enclosing,k.slice,k.resolve,
          by rw [headerCodes,types]; exact congrArg (·.codes) k.environment, k.expansion,by rw [types]; exact k.types,
          k.imports.trans (preceding_imports readScope),
          by
            rw [headerCodes,types,k.body,k.environment]
            erw [reuse_codes]
            exact ⟨row,indexed,origin.1,span,(body_iff h).mp b⟩,
          by rw [k.body,arithmetic,prefix_],
          ⟨decl,sig,found,read,k.params,k.signature⟩⟩
      cases direct
      · exact ⟨owner,at_,(lifted_iff.mp ok).2⟩
      · cases ok
        exact ⟨_,at_,rfl⟩
    · cases ok
  · cases ok

/-- A direct worker is named by the retained declaration. A lifted
    worker is named by a helper in its parent's elaboration. -/
inductive Route (file proc : String) (owner : Frame.Source) : Frame.Source → Prop where
  | direct (decl : owner.declaration.procedure = some d)
      (named : owner.resolve (Vive.Source.Targets.name d.name) = some proc) : Route file proc owner owner
  | helper (picked : Helper file proc owner worker) : Route file proc owner worker

def bare (s : Frame.Source) : Frame.Source := {s with slice? := none}

theorem bare_self (absent : s.slice? = none) : bare s = s := by
  unfold bare
  rw [←absent]

theorem Route.bare (h : Route file proc owner worker) (clean : owner.slice? = none) :
    Route file proc owner (bare worker) := by
  have absent : worker.slice? = none := by
    cases h with
    | direct => exact clean
    | helper helper => cases helper; exact clean
  rw [bare_self absent]
  exact h

theorem Route.body (h : Route file proc owner worker) : worker.body = owner.body := by
  cases h with
  | direct => rfl
  | helper helper => exact helper.body.1

theorem Route.environment (h : Route file proc owner worker) : worker.environment = owner.environment := by
  cases h with
  | direct => rfl
  | helper helper => cases helper; rfl

theorem Route.imports (h : Route file proc owner worker) : worker.imports = owner.imports := by
  cases h with
  | direct => rfl
  | helper helper => cases helper; rfl

theorem Route.replay (h : Route file proc owner worker) (first : owner.enclosing = none) :
    worker.elaborate file = owner.elaborate file := by
  cases h with
  | direct => rfl
  | helper helper => exact helper.replay first

/-- A map lookup at the original header line supplies the source of
    the worker, accounting for lexical helpers and window projections. -/
def Captured (snapshot : FramedText) (file proc : String) (codes : Header → Vive.Surface.Frame.Codes)
    (resolve : String → Option String) (s : Frame.Source) :=
  ∃ line h owner, snapshot.headers[line]? = some h ∧ AtHeader snapshot file (codes h) resolve line h owner ∧
    Route file proc owner (bare s)

theorem Captured.project (h : Captured snapshot file proc codes resolve s) :
    Captured snapshot file proc codes resolve {s with slice? := b} := h

/-- The selected worker, including a lifted helper, inherits the
    protocols of the grouped imports preceding its parent's header. -/
theorem Captured.imports (h : Captured snapshot file proc codes resolve s) :
    ∃ line header, snapshot.headers[line]? = some header ∧ s.imports = imported file snapshot.text line := by
  obtain ⟨line,header,_,found,at_,route⟩ := h
  exact ⟨line,header,found,route.imports.trans at_.imports⟩

theorem Captured.tokens (h : Captured snapshot file proc codes resolve s) :
    ∃ line header, snapshot.headers[line]? = some header ∧
      Input snapshot file line header (header.collections (codes header) s.environment.shapes s.environment.calls snapshot.names.types {}) s.body.tokens ∧
      s.body.logical.declaration = header.declaration.header ∧ s.body.logical.success = header.outputs.map (·.name) ∧
      s.body.logical.failure = header.failure := by
  obtain ⟨line,header,owner,found,h,route⟩ := h
  have body : s.body = owner.body := route.body
  have names := exit_names header h.ambientExits
  have env : s.environment = owner.environment := route.environment
  rw [body,env]
  exact ⟨line,header,found,h.source,names.1,names.2.1,names.2.2.1⟩

theorem lookup (ok : LogicalSource.find (LogicalSource.prepare schemas environment file snapshot) proc resolve = .ok (some authored)) :
    Captured snapshot file proc.name (headerCodes environment snapshot) resolve authored := by
  unfold LogicalSource.find at ok
  dsimp only at ok
  split at ok
  · rename_i item found
    rcases item with ⟨i,h⟩
    obtain ⟨owner,site,own⟩ := candidate_read ok
    have mem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some found)
    have hit := List.find?_some found
    have same : authored = owner := own
    subst authored
    obtain ⟨d,_,decl,_⟩ := site.signature
    have picked : Route file proc.name owner owner := by
      refine .direct (site.declaration ▸ decl) ?_
      rw [site.names]
      simpa [targets,decl] using hit
    exact ⟨i,h,owner,mem,site,picked.bare site.unprojected⟩
  · obtain ⟨⟨i,h⟩,first,ok⟩ := (search _ _).mp ok
    obtain ⟨owner,site,helper⟩ := candidate_read ok
    have mem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp first.member
    have route : Route file proc.name owner authored := .helper helper
    exact ⟨i,h,owner,mem,site,route.bare site.unprojected⟩

end ViveProofs.Parser.Layout.Retained
