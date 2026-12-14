-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Reference
import ViveProofs.CoreSyntax.Composition.Concrete
import ViveProofs.CoreSyntax.Headers.Frame
import ViveProofs.Parser.Family.Expansion.Source

/-! The prepared source comes from the actual two-pass family and
    fragment expansion, retaining its origin at every generated row.
    Physical declarations in the resulting composition use the
    concrete storage syntax. -/
namespace ViveProofs.CoreSyntax.Composition
open Vive.Source (expandFrame)
open Vive.Surface.Frame (Codes TemplateScope Expansion)
open Vive.Core (Result TypeScope)

def Preparation (path text : String) (deps : TemplateScope) (out : Option Expansion) (codes : Codes := {}) :=
  match out with
  | none => ¬ Parser.Family.Directive.Requested text ∨ Parser.Family.Expansion.Plain path text deps codes
  | some out => ∃ rs, Parser.Family.Expansion.File (some path) text deps rs codes ∧ Parser.Family.Expansion.capturedRows (some path) deps rs = out

theorem preparation_iff : expandFrame (some path) text deps codes = .ok out ↔ Preparation path text deps out codes := by
  cases out with
  | none => exact Parser.Family.Expansion.original_iff
  | some _ => exact Parser.Family.Expansion.source_iff

def generated (source : String) (out : Option Expansion) := (out.map (·.source)).getD source

def Context.prepared (types : TypeScope) (out : Option Expansion) : Context :=
  {types,stage:=.prepared,origins:=out.map (·.sites)}

structure Prepared (r : Reference s c) (path text : String) (deps : TemplateScope) (types : TypeScope) (codes : Codes := {}) where
  out : Option Expansion
  expansion : Preparation path text deps out codes
  certificate : Certificate r path (generated text out) (Context.prepared types out)

theorem Preparation.actual (expansion : Preparation path text deps out codes)
    (cached : Vive.Source.prepareFrame text (some path) deps exports nominalNames codes = .ok frame) : out = frame.expansion := by
  have same : expandFrame (some path) text deps codes = .ok frame.expansion := by
    rcases Headers.prepareFrame_iff.mp cached with ⟨h,_,_,_,_,rfl⟩ | ⟨_,_,h,_,rfl⟩ <;> exact h
  exact Except.ok.inj ((preparation_iff.mpr expansion).symm.trans same)

theorem Prepared.actual (cert : Prepared r path text deps types codes)
    (cached : Vive.Source.prepareFrame text (some path) deps exports nominalNames codes = .ok frame) : cert.out = frame.expansion :=
  cert.expansion.actual cached

theorem Prepared.compiler (cert : Prepared r path text deps types codes)
    (cached : Vive.Source.prepareFrame text (some path) deps exports nominalNames codes = .ok frame) :
    Program r.rules r.storage.rules path (Headers.input text frame) (Context.prepared types frame.expansion) := by
  change Program _ _ _ (generated text frame.expansion) _
  rw [← cert.actual cached]
  exact cert.certificate.program

def Reference.prepare (r : Reference s c) (path text : String) (deps : TemplateScope := {}) (types : TypeScope := {})
    (codes : Codes := {}) :
    Result (Prepared r path text deps types codes) := do
  match ok : expandFrame (some path) text deps codes with
  | .error reason => .error reason
  | .ok out =>
    let v ← r.read path (generated text out) (Context.prepared types out)
    return ⟨out,preparation_iff.mp ok,v⟩

theorem Reference.prepare_iff (r : Reference s c) :
    (r.prepare path text deps types codes).isOk ↔ ∃ out, Preparation path text deps out codes ∧
      Program r.rules r.storage.rules path (generated text out) (Context.prepared types out) := by
  constructor
  · intro ok
    cases e : r.prepare path text deps types codes with
    | error _ => rw [e] at ok; cases ok
    | ok x => exact ⟨x.out,x.expansion,x.certificate.program⟩
  · rintro ⟨out,h,syn⟩
    have e := preparation_iff.mpr h
    have found := r.read_iff.mpr syn
    unfold prepare
    split
    · rename_i _ bad; rw [e] at bad; cases bad
    · rename_i result parsed
      cases Except.ok.inj (parsed.symm.trans e)
      cases read : r.read path (generated text out) (Context.prepared types out) with
      | error _ => rw [read] at found; cases found
      | ok _ => rfl

/-- An uninstantiated fragment library can expand to comments or whitespace.
    Without an expansion the input must derive as a prepared program. -/
def Emitted (r : Reference s c) (path text : String) (types : TypeScope) (out : Option Expansion) :=
  Program r.rules r.storage.rules path (generated text out) (Context.prepared types out) ∨
    out.isSome ∧ Trivia path (generated text out)

inductive PreparedText (r : Reference s c) (path text : String) (types : TypeScope) (out : Option Expansion) where
  | program (certificate : Certificate r path (generated text out) (Context.prepared types out))
  | trivia (empty : out.isSome ∧ Trivia path (generated text out))

structure CheckedModule (r : Reference s c) (path text : String)
    (deps : TemplateScope) (types : TypeScope) (codes : Codes) where
  original : Certificate r path text {types}
  out : Option Expansion
  expansion : Preparation path text deps out codes
  prepared : PreparedText r path text types out

theorem CheckedModule.emitted (cert : CheckedModule r path text deps types codes) :
    Emitted r path text types cert.out := by
  cases cert.prepared with
  | program c => exact .inl c.program
  | trivia h => exact .inr h

theorem CheckedModule.compiler (cert : CheckedModule r path text deps types codes)
    (cached : Vive.Source.prepareFrame text (some path) deps exports nominalNames codes = .ok frame) :
    cert.out = frame.expansion ∧ Program r.rules r.storage.rules path text {types} ∧
      Emitted r path text types frame.expansion := by
  have same := cert.expansion.actual cached
  exact ⟨same,cert.original.program,same ▸ cert.emitted⟩

/-- With no expansion the Surface token profile is unchanged.
    A composed document still depends on the preparation stage. -/
private def unchangedSurface : Certificate r path text {types} →
    (out : Option Expansion) → Option (Certificate r path (generated text out) (Context.prepared types out))
  | .surface h, none => some (.surface h)
  | _, _ => none

def Reference.readModule (r : Reference s c) (path text : String)
    (deps : TemplateScope := {}) (types : TypeScope := {}) (codes : Codes := {}) :
    Result (CheckedModule r path text deps types codes) := do
  let original ← r.read path text {types}
  match ok : expandFrame (some path) text deps codes with
  | .error reason => .error reason
  | .ok out =>
    if let some cert := unchangedSurface original out then
      return ⟨original,out,preparation_iff.mp ok,.program cert⟩
    let body := generated text out
    match r.read path body (Context.prepared types out) with
    | .ok cert => return ⟨original,out,preparation_iff.mp ok,.program cert⟩
    | .error reason =>
      if h : out.isSome ∧ Trivia path body then return ⟨original,out,preparation_iff.mp ok,.trivia h⟩
      else .error reason

theorem Reference.readModule_iff (r : Reference s c) :
    (r.readModule path text deps types codes).isOk ↔
      Program r.rules r.storage.rules path text {types} ∧
        ∃ out, Preparation path text deps out codes ∧ Emitted r path text types out := by
  constructor
  · intro ok
    cases e : r.readModule path text deps types codes with
    | error _ => rw [e] at ok; cases ok
    | ok x => exact ⟨x.original.program,x.out,x.expansion,x.emitted⟩
  · rintro ⟨raw,out,expanded,valid⟩
    have first := r.read_iff.mpr raw
    unfold readModule
    cases read : r.read path text {types} with
    | error _ => rw [read] at first; cases first
    | ok original =>
      have ok := preparation_iff.mpr expanded
      split
      · rename_i _ bad; rw [ok] at bad; cases bad
      · rename_i result parsed
        cases Except.ok.inj (parsed.symm.trans ok)
        simp only [bind, Except.bind]
        cases unchangedSurface original out
        case some => rfl
        cases body : r.read path (generated text out) (Context.prepared types out) with
        | ok _ => rfl
        | error _ =>
          rcases valid with found|empty
          · have nonempty := r.read_iff.mpr found
            rw [body] at nonempty
            cases nonempty
          · simp [empty]
            rfl

end ViveProofs.CoreSyntax.Composition
