-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Execution
import Vive.Compiler.Correspondence.Lexical.Borrowed.Evaluator
import Vive.Compiler.Correspondence.Lexical.Validator

/-! Certify a family of stateful source definitions against the selected
    graph. The result exposes both execution directions for every
    supplied word and view, initial memory and provider policy. -/
namespace Vive.Compiler.Correspondence.Lexical.Borrowed
open Core Core.Reference

private def member (b : Family enabled arbiter) (verify : Verifier b.program) (key : String) : Result (Member b key (b.plans key)) := do
  let (⟨d,src⟩,hints) ← verify.read key
  let ⟨q,sym,internal⟩ ← Verifier.worker b.graph (b.symbol key)
  let plan := b.plans key
  let checked ← validate (← hints q) d.decl q (b.imports d) plan.nominal plan.encoding
  if listed : key ∈ b.members then return ⟨listed,d,src,q,sym,internal,checked.down⟩
  throw s!"unknown family member '{key}'"

structure Certificate (program : Program) (graph : Checked) (name target : String) (denials : Denials := []) (enabled := false) (nominal := false) (encoding := Encoding.packet) (arbiter : Option String := none) where
  symbol : String → String
  members : List String
  plans : Conventions
  reserved : Option String := none
  entry : Member (Family.mk (enabled := enabled) (arbiter := arbiter) program graph symbol members denials plans reserved) name ⟨nominal,encoding⟩
  selected : graph.findProc? target = some entry.proc
  closed : Family.Closed (Family.mk (enabled := enabled) (arbiter := arbiter) program graph symbol members denials plans reserved)

abbrev Certificate.family (c : Certificate program graph name target denials enabled nominal encoding arbiter) :=
  Family.mk (enabled := enabled) (arbiter := arbiter) program graph c.symbol c.members denials c.plans c.reserved

def verifyWith (reserved : Option String) {program : Program} (reader : Verifier program) (graph : Checked) (symbol : String → String)
    (name target : String) (denials : Denials := []) (enabled := false) (nominal := false) (encoding := Encoding.packet) (arbiter : Option String := none) :
    Result {c : Certificate program graph name target denials enabled nominal encoding arbiter // c.reserved = reserved} := do
  let tail := reader.tail graph symbol name
  let names := name :: tail
  let root := Convention.mk nominal encoding
  let plans := fun k => if k = name then root else
    let plan := reader.plans k
    {plan with nominal := nominal || plan.nominal}
  let b := Family.mk (enabled := enabled) (arbiter := arbiter) program graph symbol names denials plans reserved
  let ⟨first,closed⟩ ← Verifier.group (member b reader) name tail
  if mapped : symbol name = target then
    have matched : b.plans name = root := by simp [b,plans]
    let first : Member b name root := matched ▸ first
    return ⟨⟨symbol,names,plans,reserved,first,mapped ▸ Verifier.selected first.selected,closed⟩,rfl⟩
  throw s!"expected '{target}' to implement '{name}'"

def verify {program : Program} (reader : Verifier program) (graph : Checked) (symbol : String → String)
    (name target : String) (denials : Denials := []) (enabled := false) (nominal := false) (encoding := Encoding.packet) (arbiter : Option String := none) :
    Result (Certificate program graph name target denials enabled nominal encoding arbiter) :=
  (verifyWith none reader graph symbol name target denials enabled nominal encoding arbiter).map Subtype.val

namespace Certificate
variable (c : Certificate p g name target denials)

theorem emits_iff (c : Certificate p g name target denials false false layout) :
    (p.serial policy denials).produces name xs mem val final ↔ emits g c.entry.proc policy xs mem val final layout :=
  (c.entry.serial policy).given_iff (c.closed.serial policy) rfl allowed

theorem evaluate_iff (c : Certificate p g name target denials false false layout) :
    (∃ n log, (p.serial policy denials).evaluate n name xs mem = some (log,val,final)) ↔ emits g c.entry.proc policy xs mem val final layout := by
  rw [←Program.evaluate_iff]; exact c.emits_iff

theorem forward (h : (p.serial policy denials).produces name xs mem v final) :
    ∃ slots, Provider.Execution g policy oracle (start c.entry.proc xs (resultWidth c.entry.proc)) [] mem host
      (.returned v.isSome slots) final host ∧ output c.entry.profile xs v slots := by
  rw [c.entry.valid.abi.width]
  exact (c.entry.serial policy).forward (state := host) (c.closed.serial policy) rfl h

theorem backward (align : aligned c.entry.proc xs)
    (run : Provider.Execution g policy oracle (start c.entry.proc xs (resultWidth c.entry.proc)) [] mem host stop final z) :
    ∃ v slots, (p.serial policy denials).produces name xs mem v final ∧ z = host ∧ stop = .returned v.isSome slots ∧
      output c.entry.profile xs v slots := by
  rw [c.entry.valid.abi.width] at run
  exact (c.entry.serial policy).backward (c.closed.serial policy) rfl align run

theorem hosted_iff (cert : Certificate p g name target denials true) (native : HostFrame.conforms g oracle) :
    ((p.serial policy denials).on (.host true oracle)).produces name xs a val z ↔ executes g cert.entry.proc policy oracle xs a val z :=
  (cert.entry.serial policy).hosted_iff (cert.closed.serial policy) (fun _ => native) rfl

theorem projected_iff (c : Certificate p g name target denials false true layout)
    (domains : c.entry.defn.decl.accepts xs) :
    (p.serial policy denials).produces name xs m val s ↔ emits g c.entry.proc policy xs m val s layout :=
  (c.entry.serial policy).given_iff (c.closed.serial policy) rfl (Declaration.accepts_iff.mpr domains)

variable (valid : Certificate p g name target denials false true)

theorem nominal_iff (domains : valid.entry.defn.decl.accepts xs) :
    (p.serial policy denials).produces name xs m val s ↔ emits g valid.entry.proc policy xs m val s :=
  (valid.entry.serial policy).given_iff (valid.closed.serial policy) rfl (Declaration.accepts_iff.mpr domains)

theorem nominal_forward (domains : valid.entry.defn.decl.accepts xs)
    (src : (p.serial policy denials).produces name xs mem v final) :
    ∃ slots, Provider.Execution g policy oracle (start valid.entry.proc xs (resultWidth valid.entry.proc)) [] mem host
      (.returned v.isSome slots) final host ∧ output valid.entry.profile xs v slots := by
  rw [valid.entry.valid.abi.width]
  exact (valid.entry.serial policy).given_forward (state := host) (valid.closed.serial policy) rfl
    (Declaration.accepts_iff.mpr domains) src

theorem nominal_backward (domains : valid.entry.defn.decl.accepts xs) (align : aligned valid.entry.proc xs)
    (run : Provider.Execution g policy oracle (start valid.entry.proc xs (resultWidth valid.entry.proc)) [] mem host stop final z) :
    ∃ v slots, (p.serial policy denials).produces name xs mem v final ∧ z = host ∧ stop = .returned v.isSome slots ∧
      output valid.entry.profile xs v slots := by
  rw [valid.entry.valid.abi.width] at run
  exact (valid.entry.serial policy).given_backward (valid.closed.serial policy) rfl
    (Declaration.accepts_iff.mpr domains) align run

end Certificate

end Vive.Compiler.Correspondence.Lexical.Borrowed
