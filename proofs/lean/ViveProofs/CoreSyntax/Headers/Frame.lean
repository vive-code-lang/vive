-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Walk
import ViveProofs.CoreSyntax.File.Mixed

/-! The frame returned for a physical file is the result of an
    indexed lexical header walk. Optional family expansion sets
    the source used for cache keys and remaps callable origins. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Source (HeaderBindings Line FrameSource FrameInterface frameHeaders prepareFrame expandFrame)
open Vive.Source.Headers (State Context)
open Vive.Surface.Frame (Callables TypeNames Expansion TemplateScope Codes)
open Header (bind_iff)

/-- Erasing the lexical binding for a generic parameter leaves its name unchanged. -/
theorem shadowedType (s : TypeNames) (name : String) :
    (s.erase name).lookup? name = none := by
  simp [TypeNames.erase, TypeNames.lookup?]

/-- Even when a client binds the same word, a literal resolves exactly
    to the defining scope's identity, including failure when absent. -/
theorem literalType {defining client : TypeNames} (hit : client.lookup? name = some key) :
    defining.literal? client name = defining.lookup? name := by
  unfold TypeNames.literal?
  cases defining.lookup? name <;> simp [hit,guard]

theorem bodyType {s : Callables} (owned : s.scopeAt? site = some scope)
    (free : s.parameters.contains name = false) (hit : s.nominals.lookup? name = some key) :
    s.typeAt? site name = scope.nominals[name]? := by
  simp only [Callables.typeAt?,free,Bool.false_eq_true,↓reduceIte,owned]
  exact literalType hit

def start (text : String) (file : Option String) (exports : Bool) (types : HeaderBindings) (locate : Line → Line)
    (codes : Codes) : Context :=
  {types with file,exportedOnly := exports,locate,hidden := Vive.Source.Comments.hidden text,imported := codes}

def frame (text : String) (out : State) : FrameSource :=
  let s := out.scope
  {headers := out.headers,inferred := out.inferred,interfaces := out.interfaces,privateTables := s.privateTables,privateCases := s.privateCases,
   scope := {calls := Vive.Source.bindWorkers text s.calls,shapes := s.shapes,tables := s.tables,codes := s.codes}}

def Bound (text : String) (file : Option String) (exports : Bool) (types : HeaderBindings) (locate : Line → Line)
    (p : FrameSource) (codes : Codes) :=
  ∃ out, Collection text (start text file exports types locate codes) out ∧ frame text out = p

theorem frameHeaders_iff :
    frameHeaders text file exports types locate codes = .ok p ↔ Bound text file exports types locate p codes := by
  unfold frameHeaders Bound start frame
  simp only [bind_iff,pure,Except.pure,Except.ok.injEq,collect_iff]

/-- Header collection keeps the parsed rows. Only the subsequent origin mapping
    attaches an expansion to the frame. -/
theorem Bound.unexpanded (b : Bound text file exports types locate p codes) : p.expansion = none := by
  obtain ⟨_,_,rfl⟩ := b
  rfl

theorem Bound.recorded (b : Bound text file exports types locate p codes) :
    Recorded text (start text file exports types locate codes) p.headers p.interfaces := by
  obtain ⟨out,walk,rfl⟩ := b
  exact walk.recorded

theorem Bound.logical_origin (b : Bound text file exports types locate p codes) (hit : p.headers[n]? = some h) :
    let ctx := start text file exports types locate codes
    exports = false ∧ ¬Comments.Masked text n ∧ ∃ r s raw,
      (Vive.Source.Rows.all text)[n-1]? = some r ∧ r.number = n ∧ Vive.Source.Bodies.logicalHead r.slice ∧
        Read ctx s r raw ∧ renamed ctx s raw = h := by
  obtain ⟨r,s,t,index,rfl,plan⟩ := b.recorded.logical _ _ hit
  obtain ⟨visible,head,h⟩ := plan.logical
  obtain ⟨private_,raw,read,eq⟩ := h.origin
  exact ⟨private_, fun masked => visible ((ignored_iff rfl).mpr (.inr (.inr masked))),
    r,s,raw,index,rfl,head,read,eq⟩

theorem Bound.ready (b : Bound text file exports types locate p codes) : File.Ready text p := by
  obtain ⟨out,walk,rfl⟩ := b
  exact walk.recorded.aligned

def mapped (e : Expansion) (p : FrameSource) : FrameSource :=
  {p with expansion := some e, scope := {p.scope with
    calls := p.scope.calls.mapOrigins e
    codes := p.scope.codes.mapOrigins (Vive.Source.locateDeclaration e)}}

def Prepared (text : String) (file : Option String) (families : TemplateScope) (exports : Bool)
    (types : HeaderBindings) (p : FrameSource) (codes : Vive.Surface.Frame.Codes := {}) :=
  (expandFrame file text families codes = .ok none ∧ Bound text file exports types id p codes) ∨
    ∃ e raw, expandFrame file text families codes = .ok (some e) ∧
      Bound e.source file exports (types.expanded e) id raw codes ∧ mapped e raw = p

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
      cases frameHeaders e.source file exports (types.expanded e) id codes <;> simp [Except.mapError,bind,Except.bind]

def input (text : String) (p : FrameSource) := (p.expansion.map (·.source)).getD text

theorem Prepared.recorded (prep : Prepared text file families exports types p codes) :
    Recorded (input text p) (start (input text p) file exports (p.expansion.elim types types.expanded) id codes)
      p.headers p.interfaces := by
  rcases prep with ⟨_,bound⟩ | ⟨e,raw,_,bound,rfl⟩
  · simpa only [input,bound.unexpanded,Option.map_none,Option.getD_none,Option.elim] using bound.recorded
  · exact bound.recorded

theorem Prepared.ready (prep : Prepared text file families exports types p codes) : File.Ready text p :=
  prep.recorded.aligned

end ViveProofs.CoreSyntax.Headers
