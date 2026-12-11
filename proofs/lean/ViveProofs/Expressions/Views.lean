-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Frontend
import Vive.Compiler.Check
import Vive.Core.KeyLower

/-! The resolved declaration binds its original views and word values.
    Its computation observes reads, writes and calls in evaluation order.
    The compiled worker returns the same outcome and final memory,
    preserving the supplied descriptors through refusal. -/
namespace ViveProofs.Expressions.Views
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical (Packet)
open Lexical.Borrowed (Program Actuals emits)

def SourceProduces (source : Result Lexical.Borrowed.Program) (name : String) (args : Actuals) (policy : RunPolicy) (mem : Memory)
    (value : Option Packet) (final : Memory) :=
  ∃ p, source = .ok p ∧ (p.serial policy).produces name args mem value final

def Evaluated (source : Result Lexical.Borrowed.Program) (name : String) (args : Actuals) (policy : RunPolicy) (mem : Memory)
    (value : Option Packet) (final : Memory) :=
  ∃ p fuel trace, source = .ok p ∧ (p.serial policy).evaluate fuel name args mem = some (trace,value,final)

def CompiledEmits (compiled : Result Checked) (root : String) (args : Actuals) (policy : RunPolicy) (mem : Memory)
    (value : Option Packet) (final : Memory) (format := Lexical.Encoding.packet) :=
  ∃ input graph names q, compiled = .ok input ∧ input.prepareRoots root = .ok (graph,names) ∧
    graph.findProc? root = some q ∧ emits graph q policy args mem value final format

abbrev Selector := Checked → String → Result (Checked × Selection.Names)

/-- The resolved lexical input and the compiler-selected graph
    for a particular entry. -/
structure Preparation (source : Result α) (compiled : Result Checked) (target : String) (select : Selector := Checked.prepareRoots) where
  front : α
  resolved : source = .ok front
  input : Checked
  built : compiled = .ok input
  graph : Checked
  names : Selection.Names
  selected : select input target = .ok (graph,names)

def Preparation.read (source : Result α) (compiled : Result Checked) (target : String) (select : Selector := Checked.prepareRoots) :
    Result (Preparation source compiled target select) := do
  match source, compiled with
  | .error why, _ | _, .error why => throw why
  | .ok front, .ok input =>
    match s : select input target with
    | .error why => throw why
    | .ok (graph,names) =>
      return ⟨front,rfl,input,rfl,graph,names,s⟩

structure Translation (meaning : α → Lexical.Borrowed.Program) (source : Result α) (compiled : Result Checked) (root target : String) (enabled nominal := false)
    (format : α → Lexical.Encoding := fun _ => .packet) (select : Selector := Checked.prepareRoots) extends Preparation source compiled target select where
  lexical : Lexical.Borrowed.Certificate (meaning front) graph root target [] enabled nominal (format front)

def Translation.project (meaning : α → Lexical.Borrowed.Program) (format : α → Lexical.Encoding) (source : Result α) (compiled : Result Checked) (root target : String)
    {enabled nominal : Bool} (verify : ∀ front (_input : Checked) graph (_ : Selection.Names), Result (Lexical.Borrowed.Certificate (meaning front) graph root target [] enabled nominal (format front)))
    (select : Selector := Checked.prepareRoots) :
    Result (Translation meaning source compiled root target enabled nominal format select) := do
  let s ← Preparation.read source compiled target select
  return ⟨s,← verify s.front s.input s.graph s.names⟩

def Translation.check (meaning : α → Lexical.Borrowed.Program) (source : Result α) (compiled : Result Checked) (root target : String)
    {enabled nominal : Bool} (verify : ∀ front graph (_ : Selection.Names), Result (Lexical.Borrowed.Certificate (meaning front) graph root target [] enabled nominal))
    (select : Selector := Checked.prepareRoots) :
    Result (Translation meaning source compiled root target enabled nominal (select := select)) :=
  Translation.project meaning (fun _ => .packet) source compiled root target (fun f _ g n => verify f g n) select

abbrev Certificate := Translation (fun f : Vive.Surface.Frontend => Program.ofModule f.checked)

def check (source : Result Vive.Surface.Frontend) (compiled : Result Checked) (root target : String) :
    Result (Certificate source compiled root target) :=
  Translation.check _ source compiled root target (fun front graph names =>
    Lexical.Borrowed.certifyFrontend front graph names root target)

abbrev Text (text root : String) (target := root) := Certificate (Lexical.resolveText text) (Vive.Compiler.fromSource text) root target

def certifyText (text root : String) (target := root) : Result (Text text root target) :=
  check (Lexical.resolveText text) (Vive.Compiler.fromSource text) root target

abbrev Files (files : Vive.Source.Files) (root : String) (target := root) :=
  Certificate (Lexical.resolveFiles files) (Vive.Compiler.fromFiles files) root target

def certifyFiles (files : Vive.Source.Files) (root : String) (target := root) : Result (Files files root target) :=
  check (Lexical.resolveFiles files) (Vive.Compiler.fromFiles files) root target

namespace Translation
variable {α : Type} {meaning : α → Lexical.Borrowed.Program} {src : Result α}
variable (c : Translation meaning src compiled root target)

theorem original (c : Translation meaning src compiled root target enabled nominal format select) : src.map meaning = .ok (meaning c.front) := by
  simp [c.resolved,Except.map]

theorem compiled_iff : CompiledEmits compiled target args policy mem value final ↔
    emits c.graph c.lexical.entry.proc policy args mem value final := by
  have selected := c.lexical.selected
  simp at selected
  simp [CompiledEmits,c.built,c.selected,selected]

/-- The selected invocation has the same result on any memory that
    agrees at all its readable byte positions. Its final state replays
    the same edits, all of them within its editable arguments. -/
theorem locality (h : CompiledEmits compiled target args policy mem value final) :
    Lexical.Borrowed.Writes.Replays (c.lexical.reads args) (c.lexical.writes args)
      (fun m s => CompiledEmits compiled target args policy m value s) mem final :=
  (c.lexical.locality (c.compiled_iff.mp h)).map (fun _ _ r => c.compiled_iff.mpr r)

include c in
theorem emits_iff : SourceProduces (src.map meaning) root args policy mem value final ↔
    CompiledEmits compiled target args policy mem value final := by
  rw [c.compiled_iff]
  simpa [SourceProduces,c.original] using
    c.lexical.emits_iff (policy := policy) (xs := args) (mem := mem) (val := value) (final := final)

include c in
theorem evaluate_iff : Evaluated (src.map meaning) root args policy mem value final ↔
    CompiledEmits compiled target args policy mem value final := by
  rw [c.compiled_iff]
  simpa [Evaluated,c.original] using
    c.lexical.evaluate_iff (policy := policy) (xs := args) (mem := mem) (val := value) (final := final)

end Translation

namespace Certificate
variable (c : Certificate src compiled root target)

theorem original : Program.resolved src = .ok (Program.ofModule c.front.checked) := Translation.original c

theorem compiled_iff : CompiledEmits compiled target args policy mem value final ↔
    emits c.graph c.lexical.entry.proc policy args mem value final := Translation.compiled_iff c

theorem locality (h : CompiledEmits compiled target args policy mem value final) :
    Lexical.Borrowed.Writes.Replays (c.lexical.reads args) (c.lexical.writes args)
      (fun m s => CompiledEmits compiled target args policy m value s) mem final := Translation.locality c h

include c in
theorem emits_iff : SourceProduces (Program.resolved src) root args policy mem value final ↔
    CompiledEmits compiled target args policy mem value final := Translation.emits_iff c

include c in
theorem evaluate_iff : Evaluated (Program.resolved src) root args policy mem value final ↔
    CompiledEmits compiled target args policy mem value final := Translation.evaluate_iff c

end Certificate

theorem text_iff (c : Text text root target) :
    SourceProduces (Program.fromText text) root args policy mem value final ↔
      CompiledEmits (Vive.Compiler.fromSource text) target args policy mem value final := c.emits_iff

theorem files_iff (c : Files files root target) :
    SourceProduces (Program.fromFiles files) root args policy mem value final ↔
      CompiledEmits (Vive.Compiler.fromFiles files) target args policy mem value final := c.emits_iff

end ViveProofs.Expressions.Views
