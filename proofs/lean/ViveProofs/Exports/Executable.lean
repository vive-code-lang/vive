-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Document
import ViveProofs.Wire.Decimal

/-! The standalone word entry uses an automatic result object and calls
    the public wrapper. A refusal exits before printf. A success requests
    one canonical unsigned decimal line. -/
namespace ViveProofs.Exports.Executable
open Vive.Core Reference
open Vive.C.Scalar
open Vive.Compiler.Correspondence

def driver : String :=
  "int main(void) {\n  uint64_t result;\n  if (!vive_core_main(&result)) return 1;\n  printf(\"%\" PRIu64 \"\\n\", result);\n  return 0;\n}"

def program (product : Vive.C.Export) : Vive.C.TranslationUnit :=
  { product.unit with
    declarations := product.unit.declarations ++ ["#include <inttypes.h>", "#include <stdio.h>"]
    definitions := product.unit.definitions ++ [driver] }

structure Config where
  trusted : List String := []
  options : Optimizer.Options := {}
  policy : Loops.PolicyFile := {}

def Config.emit (cfg : Config) (p : Checked) :=
  Vive.Compiler.executable p false cfg.policy cfg.trusted cfg.options

def Config.body (cfg : Config) (p : Checked) :=
  renderExport p "main" "vive_core_main" cfg.trusted .external cfg.policy cfg.options

theorem generated (cfg : Config) (visible : p.entry "main" = .ok q)
    (plain : Vive.Compiler.Service.selected p = false) (checked : Vive.Compiler.checkWordMain p = .ok ())
    (built : cfg.body p = .ok product) : cfg.emit p = .ok (program product) := by
  unfold Config.body at built
  simp [Config.emit,Vive.Compiler.executable,visible,plain,checked,built,discard,program,bind,Except.bind,pure,Except.pure]
  rfl

/-- The function called by this driver accepts only its one result pointer. -/
def Signature (a : Adapter) : Prop :=
  a.name = "vive_core_main" ∧ a.inputs = [] ∧ a.result = .u64

instance (a : Adapter) : Decidable (Signature a) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

structure Main (p graph : Checked) (cfg : Config) where
  code : Artifact graph "main" (cfg.body p)
  output : cfg.emit p = .ok (program code.product)
  matched : Signature code.call.adapter
  inputs : code.call.inputs = []

private def Config.optimized (cfg : Config) (p : Checked) : Result Checked := do
  let selected ← lowerKeys p "main"
  let entry ← Native.prepareCallable selected "main" "vive_core_main" false false cfg.policy cfg.options
  return entry.lowering.graph

def read (p graph : Checked) (cfg : Config := {}) : Result (Main p graph cfg) := do
  match visible : p.entry "main" with
  | .error why => throw why
  | .ok _ =>
    if plain : Vive.Compiler.Service.selected p = false then
      match checked : Vive.Compiler.checkWordMain p with
      | .error why => throw why
      | .ok () =>
        let code ← Vive.Compiler.Rendered.readArtifact graph "main" (cfg.body p)
          (Thunk.mk fun _ => cfg.optimized p)
        if sig : Signature code.call.adapter then
          have empty : code.call.inputs = [] := by
            have width := input_length code.call
            rw [sig.2.1] at width
            exact List.eq_nil_of_length_eq_zero width.symm
          return ⟨code,generated cfg visible plain checked code.emitted,sig,empty⟩
        throw "expected a word result from vive_core_main"
    throw "entry uses the service driver"

/-- Location 0 denotes the driver's automatic uint64_t object. -/
def storage : Store := put (fun _ => none) 0 ⟨.u64, none, true⟩

inductive Outcome where
  | undefined
  | running
  | exited (code : Nat) (write : String)
  deriving Repr, DecidableEq

/-- Data requested by printf and the process exit code after return. -/
def observation : Option UInt64 → Outcome
  | none => .exited 1 ""
  | some word => .exited 0 (toString (word.toNat : Int) ++ "\n")

def finish : Status → Outcome
  | .undefined => .undefined
  | .running _ => .running
  | .returned false _ => .exited 1 ""
  | .returned true out =>
    match (out 0).bind (·.contents) with
    | some n => .exited 0 (toString n ++ "\n")
    | none => .undefined

/-- Evaluate the fixed main definition using the function it names and
    the separate worker definition inspected inside the same C unit. -/
def run (entry wrapper worker : String) (fuel : Nat) (texts : List String := []) : Outcome :=
  match Parser.parseAdapter wrapper with
  | none => .undefined
  | some a =>
    if entry = driver ∧ Signature a then finish (Shared.runExport wrapper worker [] 0 storage fuel texts)
    else .undefined

private theorem observation_inj {v w} (eq : observation v = observation w) : v = w := by
  cases v <;> cases w <;> simp [observation] at *
  rename_i a b
  have h : toString (a.toNat : Int) = toString (b.toNat : Int) := by
    apply String.ext
    exact List.append_cancel_right (congrArg String.toList eq)
  have := congrArg String.toInt? h
  rw [Wire.parse_rendered,Wire.parse_rendered] at this
  exact UInt64.toNat_inj.mp (Int.ofNat.inj (Option.some.inj this))

private theorem finish_return (p : Publication .u64 i 0 storage slots ok final) :
    (hostResult 0 ok final).isSome = ok ∧ finish (.returned ok final) = observation (hostResult 0 ok final) := by
  cases p with
  | refused => exact ⟨rfl,rfl⟩
  | published _ fit _ => simp [hostResult,put,finish,observation,Renderer.Workers.decoded _ fit]

namespace Main
variable (e : Main p graph cfg)

def unit := program e.code.product

theorem present : Occurs driver e.unit.render ∧ Occurs e.code.call.text e.unit.render ∧
    Occurs e.code.call.image.definition.text e.unit.render := by
  refine ⟨inUnit _ ?_,inUnit _ ?_,inUnit _ ?_⟩
  · simp [unit,program]
  · exact List.mem_append_left _ (List.mem_of_getLast? e.code.call.last)
  · exact List.mem_append_left _ e.code.call.image.definition.member

def execute (fuel : Nat) := run driver e.code.call.text e.code.call.image.definition.text fuel e.unit.definitions

private theorem bound : Carriers e.code.call.inputs [] := by
  rw [e.inputs]
  exact ⟨rfl,by simp⟩

private theorem operates (fuel) : e.execute fuel = finish (e.code.run [] 0 storage fuel) := by
  simp [execute,run,Renderer.Shared.export_eq,e.code.call.parsed,e.matched,unit,program,Artifact.append e.code e.bound]

private theorem good : valid e.code.call.inputs [] := by
  rw [e.inputs]
  rfl

private theorem writable : Writable e.code.call.adapter.result 0 storage := by
  rw [e.matched.2.2]
  exact ⟨none,rfl⟩

theorem step (fuel) :
    (∃ st, e.code.run [] 0 storage fuel = .running st ∧ e.execute fuel = .running) ∨
    (∃ value final, e.code.run [] 0 storage fuel = .returned value.isSome final ∧
      hostResult 0 value.isSome final = value ∧ e.execute fuel = observation value) := by
  have h := e.code.agreement (m := {}) (policy := {}) e.bound e.good e.writable fuel
  rw [e.operates]
  cases ran : e.code.run [] 0 storage fuel with
  | undefined => rw [ran] at h; exact h.elim
  | running st => exact .inl ⟨_,rfl,rfl⟩
  | returned ok final =>
    rw [ran,e.matched.2.2] at h
    obtain ⟨_,_,pub⟩ := h
    obtain ⟨status,answer⟩ := finish_return pub
    exact .inr ⟨hostResult 0 ok final,final,by rw [status],by rw [status],answer⟩

theorem returned_iff : (∃ fuel, e.execute fuel = observation value) ↔
    Document.Returned e.code [] 0 storage value := by
  constructor
  · rintro ⟨fuel,ran⟩
    rcases e.step fuel with ⟨_,_,more⟩ | ⟨answer,final,executed,stored,obs⟩
    · cases value <;> rw [more] at ran <;> cases ran
    · cases observation_inj (obs.symm.trans ran)
      exact ⟨fuel,final,executed,stored⟩
  · rintro ⟨fuel,final,ran,stored⟩
    change e.code.run [] 0 storage fuel = _ at ran
    rcases e.step fuel with ⟨_,more,_⟩ | ⟨answer,last,executed,got,obs⟩
    · rw [more] at ran
      cases ran
    · obtain ⟨ok,same⟩ := Status.returned.inj (executed.symm.trans ran)
      rw [ok,same,stored] at got
      exact ⟨fuel,got.symm ▸ obs⟩

theorem answer_iff : (∃ fuel, e.execute fuel = observation value) ↔
    Answer graph "main" policy #[none] mem 0 value.isSome value := by
  rw [e.returned_iff]
  unfold Document.Returned
  change (∃ fuel final, e.code.run [] 0 storage fuel = _ ∧ _) ↔ _
  rw [e.code.selected_iff (policy := policy) (m := mem) e.bound e.good e.writable, e.inputs]
  rfl

theorem lexical_iff (lex : Lexical.Validation prog graph symbol root "main") :
    prog.returns root [] value ↔ ∃ fuel, e.execute fuel = observation value := by
  rw [e.returned_iff]
  exact e.code.lexical_iff lex (by simp [e.inputs]) e.bound e.good e.writable

/-- Resolve the original document before physical planning and compare
    its lexical interpreter with the generated process observation. -/
theorem interpreter_iff (doc : Expressions.Document.Certificate src compiled root "main")
    (e : Main doc.input doc.graph cfg) :
    Expressions.Document.Interpreted (Lexical.Program.resolved src) root [] value ↔
      ∃ fuel, e.execute fuel = observation value := by
  simp only [Expressions.Document.interpreted_iff,Expressions.Document.SourceReturns,
    doc.original,Except.ok.injEq,exists_eq_left']
  exact e.lexical_iff doc.lexical.checked

end Main

structure Captured (files : Vive.Source.Files) (cfg : Config) where
  source : Surface.Translation files "main"
  main : Main source.input source.selected.graph cfg

def certifyFiles (files : Vive.Source.Files) (cfg : Config := {}) : Result (Captured files cfg) := do
  let source ← Surface.certify files "main"
  return ⟨source, ← read source.input source.selected.graph cfg⟩

theorem Captured.emitted (c : Captured files cfg) :
    (Vive.Compiler.fromFiles files).bind cfg.emit = .ok c.main.unit := by
  simp only [c.source.loaded,Except.bind]
  exact c.main.output

theorem Captured.answer_iff (c : Captured files cfg) :
    (∃ fuel, c.main.execute fuel = observation value) ↔
      Answer c.source.selected.whole.meaning "main" policy #[none] mem 0 value.isSome value := by
  simpa only [Answer, AnswerWith, Specification.completed_iff c.source.selected.whole] using
    c.main.answer_iff (value := value) (policy := policy) (mem := mem)

end ViveProofs.Exports.Executable
