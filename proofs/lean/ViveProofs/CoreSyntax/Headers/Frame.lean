-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Walk
import ViveProofs.CoreSyntax.File.Mixed

/-! The frame returned for a physical file is the result of an
    indexed lexical header walk. Optional family expansion sets
    the source used for cache keys and remaps callable origins. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Source (HeaderBindings Line FrameSource FrameInterface frameHeaders prepareFrame expandFrame)
open Vive.Source.Headers (State Context)
open Vive.Surface.Frame (TypeNames Expansion TemplateScope Codes)
open Header (bind_iff)
open Vive.Source.LocalNames (Scope)

/-- A rewritten call has exactly one visible candidate. Record the
    spelling and each absent alternative for incremental resolution. -/
theorem openedCall (s : Vive.Surface.Frame.Callables) (changed : target ≠ name)
    (result : s.prefixTarget shapes params name = .ok (target,misses)) :
    ∃ hit absent,
      (s.localTargets.prefixes.map (· ++ Vive.Source.Targets.name name)).partition s.contains = ([hit],absent) ∧
      target = hit ++ name.drop (Vive.Source.Targets.name name).length ∧
      misses = Vive.Source.Targets.name name :: absent := by
  unfold Vive.Surface.Frame.Callables.prefixTarget at result
  simp only [pure_bind] at result
  split at result
  · cases result; contradiction
  split at result
  · cases result; contradiction
  generalize (s.localTargets.prefixes.map (· ++ Vive.Source.Targets.name name)).partition s.contains = pair at result ⊢
  obtain ⟨hits,absent⟩ := pair
  cases hits with
  | nil => cases result; contradiction
  | cons hit tail =>
    cases tail with
    | nil => cases result; exact ⟨hit,absent,rfl,rfl,rfl⟩
    | cons _ _ => cases result

/-- An explicit lexical binding wins over every opened family. -/
theorem selectedType (s : TypeNames) (bound : s.bindings[name]? = some target) :
    s.lookup? name = some target := by
  simp [TypeNames.lookup?, bound]

/-- Removing a binding for a generic parameter protects it from the
    family lookup while the declaration is read. -/
theorem shadowedType (s : TypeNames) (opened : s.prefixes.isEmpty = false) (name : String) :
    (s.erase name).lookup? name = some name := by
  apply selectedType
  simp [TypeNames.erase, opened, TypeNames.insert]

theorem competingTypes (s : TypeNames) (opened : s.prefixes = [a,b]) (unbound : s.bindings[name]? = none)
    (first : s.provider? (a ++ name) = some x) (second : s.provider? (b ++ name) = some y)
    (different : x ≠ y) : s.lookup? name = none := by
  simp [Id.run, TypeNames.lookup?, TypeNames.opened?, TypeNames.selection, opened, unbound, first, second, different]
  split <;> simp [Except.toOption]

def start (text : String) (file : Option String) (exports : Bool) (types : HeaderBindings) (locate : Line → Line)
    (localNames : Scope) (codes : Codes) : Context :=
  {types with file,exportedOnly := exports,types := types.types.insertMany localNames.types,
              owned := localNames.owned,locate,hidden := Vive.Source.Comments.hidden text,imported := codes}

def frame (out : State) (localNames : Scope) : FrameSource :=
  let s := out.scope
  let calls := {s.calls with nominals := localNames.types, localTargets := localNames.targets,
                              emptyOwners := Vive.Source.bindFactories s.calls}
  {localNames,headers := out.headers,interfaces := out.interfaces,privateTables := s.privateTables,
   privateCases := s.privateCases,
   scope := {calls,shapes := s.shapes,tables := s.tables,codes := s.codes}}

def Bound (text : String) (file : Option String) (exports : Bool) (types : HeaderBindings) (locate : Line → Line)
    (p : FrameSource) (codes : Codes) :=
  ∃ localNames, Vive.Source.LocalNames.read file text (Vive.Source.Comments.hidden text) types.types = .ok localNames ∧
    ∃ out, Collection text (start text file exports types locate localNames codes) out ∧ frame out localNames = p

theorem frameHeaders_iff :
    frameHeaders text file exports types locate codes = .ok p ↔ Bound text file exports types locate p codes := by
  unfold frameHeaders Bound start frame
  simp only [bind_iff,pure,Except.pure,Except.ok.injEq,collect_iff]

/-- Header collection keeps the parsed rows. Only the subsequent origin mapping
    attaches an expansion to the frame. -/
theorem Bound.unexpanded (b : Bound text file exports types locate p codes) : p.expansion = none := by
  obtain ⟨_,_,_,_,rfl⟩ := b
  rfl

theorem Bound.recorded (b : Bound text file exports types locate p codes) :
    Recorded text (start text file exports types locate p.localNames codes) p.headers p.interfaces := by
  obtain ⟨_,_,out,walk,rfl⟩ := b
  exact walk.recorded

theorem Bound.logical_origin (b : Bound text file exports types locate p codes) (hit : p.headers[n]? = some h) :
    let ctx := start text file exports types locate p.localNames codes
    exports = false ∧ ¬Comments.Masked text n ∧ ∃ r s overlay raw,
      (Vive.Source.Rows.all text)[n-1]? = some r ∧ r.number = n ∧ Vive.Source.Bodies.logicalHead r.slice ∧
        Read ctx s r overlay raw ∧ renamed ctx s raw = h := by
  obtain ⟨r,s,t,index,rfl,plan⟩ := b.recorded.logical _ _ hit
  obtain ⟨visible,head,h⟩ := plan.logical
  obtain ⟨private_,ov,raw,read,eq⟩ := h.origin
  exact ⟨private_, fun masked => visible ((ignored_iff rfl).mpr (.inr (.inr masked))),
    r,s,ov,raw,index,rfl,head,read,eq⟩

theorem Bound.ready (b : Bound text file exports types locate p codes) : File.Ready text p := by
  obtain ⟨_,_,out,walk,rfl⟩ := b
  exact walk.recorded.aligned

def mapped (e : Expansion) (p : FrameSource) : FrameSource :=
  {p with expansion := some e, scope := {p.scope with
    calls := p.scope.calls.mapOrigins e.locate
    codes := p.scope.codes.mapOrigins (Vive.Source.locateDeclaration e)}}

def Prepared (text : String) (file : Option String) (families : TemplateScope) (exports : Bool)
    (types : HeaderBindings) (p : FrameSource) (codes : Vive.Surface.Frame.Codes := {}) :=
  (expandFrame file text families codes = .ok none ∧ Bound text file exports types id p codes) ∨
    ∃ e raw, expandFrame file text families codes = .ok (some e) ∧ Bound e.source file exports types id raw codes ∧ mapped e raw = p

theorem prepareFrame_iff :
    prepareFrame text file families exports types codes = .ok p ↔ Prepared text file families exports types p codes := by
  simp only [prepareFrame,Vive.Source.expandedHeaders,Prepared,←frameHeaders_iff]
  cases expandFrame file text families codes with
  | error e => simp [bind,Except.bind]
  | ok maybe =>
    cases maybe with
    | none => simp [bind_iff,pure,Except.pure]
    | some e =>
      simp only [bind_iff,pure,Except.pure,Except.ok.injEq]
      simp [mapped,exists_and_left]
      cases frameHeaders e.source file exports types id codes <;> simp [Except.mapError,bind,Except.bind]

def input (text : String) (p : FrameSource) := (p.expansion.map (·.source)).getD text

theorem Prepared.recorded (prep : Prepared text file families exports types p codes) :
    Recorded (input text p) (start (input text p) file exports types id p.localNames codes) p.headers p.interfaces := by
  rcases prep with ⟨_,bound⟩ | ⟨e,raw,_,bound,rfl⟩
  · simpa only [input,bound.unexpanded,Option.map_none,Option.getD_none] using bound.recorded
  · exact bound.recorded

theorem Prepared.ready (prep : Prepared text file families exports types p codes) : File.Ready text p :=
  prep.recorded.aligned

end ViveProofs.CoreSyntax.Headers
