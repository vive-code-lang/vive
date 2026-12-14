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

/-- The original logical procedure before any helper selection. -/
structure AtHeader (snapshot : FramedText) (file : String) (env : Vive.Source.FrameInterface)
    (resolve : String → Option String) (line : Nat) (h : Header) (owner : Frame.Source) : Prop where
  ordinary : ¬h.instructions ∧ h.declaration.words.head? ≠ some "extern"
  declaration : owner.declaration = h.declaration
  original : owner.enclosing = none
  unprojected : owner.slice? = none
  names : owner.resolve = resolve
  environment : owner.environment = env
  expansion : owner.expansion = snapshot.expansion
  defaults : owner.defaults = h.headers.defaults.forBody
  types : owner.types = headerTypes snapshot h
  imports : owner.imports = imported file snapshot.text line
  source : Input snapshot file line h (h.collections env) owner.body.tokens
  ambientExits : h.exits (ambient snapshot.text snapshot.sites line) (prefixAt file snapshot.text line) = owner.body.logical
  signature : ∃ d sig, h.declaration.procedure = some d ∧ declaredProc d.name = .ok sig ∧
    owner.params = sig.params ∧ (Flat d.frame → owner.signature = d.frame)

def Selected (file proc : String) (direct : Bool) (owner worker : Frame.Source) :=
  if direct then worker = owner else Helper file proc owner worker

theorem candidate_read (ok :
    let doc := LogicalSource.prepare schemas environment file captured
    candidate doc proc resolve direct (LogicalSource.entry doc.toContext (line,h)) = .ok (some authored)) :
    ∃ owner, AtHeader captured file (environment.forBody captured.sites) resolve line h owner ∧
      Selected file proc.name direct owner authored.source := by
  dsimp only at ok
  unfold candidate at ok
  obtain ⟨body,loaded,ok⟩ := bind_ok ok
  cases body with
  | none => cases ok
  | some body =>
    change LogicalSource.headerBody (LogicalSource.prepare _ _ _ _).toContext (line,h) = .ok (some body) at loaded
    unfold LogicalSource.headerBody at loaded
    dsimp only at loaded
    split at loaded
    · rename_i decl found
      obtain ⟨sig,read,loaded⟩ := bind_ok loaded
      split at loaded
      · cases loaded
      rename_i ordinary
      simp only [Bool.or_eq_true,beq_iff_eq,not_or] at ordinary
      obtain ⟨_,_,loaded⟩ := bind_ok loaded
      split at loaded
      · rename_i row before matched
        obtain ⟨indexed,rfl⟩ := scanned_row_iff.mp matched
        cases loaded
        dsimp only at ok
        split at ok
        · cases ok
        obtain ⟨_,_,ok⟩ := bind_ok ok
        obtain ⟨d,parsed,ok⟩ := bind_ok ok
        obtain ⟨o,linked,ok⟩ := bind_ok ok
        obtain ⟨scope,readScope,parsed⟩ := bind_ok parsed
        obtain ⟨tokens,b,parsed⟩ := bind_ok parsed
        obtain ⟨arithmetic,prefix_⟩ := preceding_source readScope
        have k := definition_bound rfl rfl parsed linked
        let owner := o.base.owner
        have origin : row.number = line ∧ CoreSyntax.File.Authored captured.text row := by
          cases line with
          | zero => cases indexed
          | succ n => exact CoreSyntax.File.lookup indexed
        have span := (CoreSyntax.Logical.indented_iff (origin.2.through h.trailing)).mp rfl
        have types : headerTypes captured h =
            sig.params.foldl Vive.Surface.Frame.TypeNames.erase captured.names.types := by
          simp [headerTypes,found,read,Option.bind,Except.toOption]
        have at_ : AtHeader captured file (environment.forBody captured.sites) resolve line h owner :=
          ⟨by simpa using ordinary,k.decl,k.enclosing,k.slice,k.resolve,
            k.environment, k.expansion,k.defaults,by rw [types]; exact k.types,
            k.imports.trans (preceding_imports readScope),
            by
              rw [k.body]
              exact ⟨row,indexed,origin.1,span,(body_iff h).mp b⟩,
            by rw [k.body,arithmetic,prefix_],
            ⟨decl,sig,found,read,k.params,k.signature⟩⟩
        cases direct
        · exact ⟨owner,at_,((lifted_iff o).mp ⟨_,ok,rfl⟩).2⟩
        · cases ok
          exact ⟨_,at_,rfl⟩
      · cases loaded
    · cases loaded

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

/-- A helper can change its declaration, signature, parameters and parent.
    Everything else, including the complete lexical context, is inherited. -/
theorem Route.context (h : Route file proc owner worker) :
    {worker with declaration := owner.declaration,signature := owner.signature,
                 params := owner.params,enclosing := owner.enclosing} = owner := by
  cases h with
  | direct => rfl
  | helper helper => cases helper; rfl

theorem Route.bare (h : Route file proc owner worker) (clean : owner.slice? = none) :
    Route file proc owner (bare worker) := by
  have absent : worker.slice? = none := (congrArg (·.slice?) h.context).trans clean
  rw [bare_self absent]
  exact h

theorem Route.replay (h : Route file proc owner worker) (first : owner.enclosing = none) :
    worker.elaborate file = owner.elaborate file := by
  cases h with
  | direct => rfl
  | helper helper => exact helper.replay first

/-- A map lookup at the original header line supplies the source of
    the worker, accounting for lexical helpers and window projections. -/
def Captured (snapshot : FramedText) (file proc : String) (env : Vive.Source.FrameInterface)
    (resolve : String → Option String) (s : Frame.Source) :=
  ∃ line h owner, snapshot.headers[line]? = some h ∧ AtHeader snapshot file env resolve line h owner ∧
    Route file proc owner (bare s)

theorem Captured.project (h : Captured snapshot file proc env resolve s) :
    Captured snapshot file proc env resolve {s with slice? := b} := h

/-- The same header supplies the worker's tokens, ambient exits, place
    defaults and preceding protocol imports, including for lifted helpers. -/
theorem Captured.tokens (h : Captured snapshot file proc env resolve s) :
    ∃ line header, snapshot.headers[line]? = some header ∧
      Input snapshot file line header (header.collections env) s.body.tokens ∧
      s.body.logical.declaration = header.declaration.header ∧ s.body.logical.success = header.outputs.map (·.name) ∧
      s.body.logical.failure = header.failure ∧
      s.defaults = header.headers.defaults.forBody ∧ s.imports = imported file snapshot.text line := by
  obtain ⟨line,header,owner,found,h,route⟩ := h
  have body : s.body = owner.body := congrArg (·.body) route.context
  have names := exit_names header h.ambientExits
  rw [body]
  exact ⟨line,header,found,h.source,names.1,names.2.1,names.2.2.1,
    (congrArg (·.defaults) route.context).trans h.defaults,(congrArg (·.imports) route.context).trans h.imports⟩

theorem lookup (ok : LogicalSource.find (LogicalSource.prepare schemas environment file snapshot) proc resolve = .ok (some authored)) :
    Captured snapshot file proc.name (environment.forBody snapshot.sites) resolve authored.source := by
  let doc := LogicalSource.prepare schemas environment file snapshot
  have source (item : LogicalSource.Entry file) (mem : item ∈ doc.headers) :
      ∃ i h, snapshot.headers[i]? = some h ∧ item = LogicalSource.entry doc.toContext (i,h) := by
    obtain ⟨⟨i,h⟩,inTable,rfl⟩ := List.mem_map.mp mem
    exact ⟨i,h,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp inTable,rfl⟩
  unfold LogicalSource.find at ok
  dsimp only at ok
  split at ok
  · rename_i item found
    obtain ⟨i,h,mem,rfl⟩ := source item (List.mem_of_find?_eq_some found)
    obtain ⟨parent,site,own⟩ := candidate_read ok
    have hit := List.find?_some found
    have same : authored.source = parent := own
    rw [same]
    obtain ⟨d,_,decl,_⟩ := site.signature
    have picked : Route file proc.name parent parent := by
      refine .direct (site.declaration ▸ decl) ?_
      rw [site.names]
      simpa [targets,LogicalSource.entry,decl] using hit
    exact ⟨i,h,parent,mem,site,picked.bare site.unprojected⟩
  · have found : ∃ item ∈ doc.headers, candidate doc proc resolve false item = .ok (some authored) := by
      split at ok
      · rename_i helper hit
        cases ok
        obtain ⟨item,mem,read⟩ := Option.map_eq_some.mp hit
        exact ⟨item,List.mem_of_find?_eq_some mem,read⟩
      · obtain ⟨item,first,read⟩ := (search _ _).mp ok
        exact ⟨item,first.member,read⟩
    obtain ⟨item,mem,read⟩ := found
    obtain ⟨i,h,stored,rfl⟩ := source item mem
    obtain ⟨owner,site,helper⟩ := candidate_read read
    have route : Route file proc.name owner authored.source := .helper helper
    exact ⟨i,h,owner,stored,site,route.bare site.unprojected⟩

end ViveProofs.Parser.Layout.Retained
