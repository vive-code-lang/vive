-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Refusals
import ViveProofs.Packages.Refinements.Paths
import Vive.Core.Reference.Provider.Calls.Check

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Reference
open Refinement (Contracts)
variable {p : Checked} {q : CheckedProc} {total : Totals}

def clean (rules : Contracts) (total : Totals) (q : CheckedProc) :=
  !q.excludesExplicitFault || (q.code.all possible &&
    (rules[q.decl.name]?).any (fun c => (checkSplit q c (context q) total rules).isOk))

/-- Resolve each claimed exclusion against the body and ranges of
the linked procedure. -/
structure Safe (p : Checked) (rules : Contracts) (total : Totals) extends Program p rules where
  quiet : consistent p total
  excluded : p.procs.all (clean rules total)

def validateSafe (p : Checked) (rules : Contracts) (total := p.withoutErr) : Except String (Safe p rules total) := do
  let cert ← validateProgram p rules
  if reliable : consistent p total then
    if solved : p.procs.all (clean rules total) then return ⟨cert,reliable,solved⟩
    throw "unresolved split exit"
  throw "a guaranteed call contains a refusal exit"

theorem Safe.visible (cert : Safe p rules total) (lookup : q ∈ p.procs) (entered : Entered rules q args)
    (supply : Provider.Supplies p oracle (Replies rules total))
    (ran : Provider.Prefix p policy oracle q args m host f stack mem state)
    (fault : f.proc.code[f.pc]? = some .fault) : f.proc.excludesExplicitFault = false := by
  obtain ⟨_,body,entry,path⟩ := cert.toProgram.prefix_ provided lookup entered supply ran
  have accept := List.all_eq_true.mp cert.excluded f.proc body
  unfold clean at accept
  rcases Bool.or_eq_true_iff.mp accept with plain|yes
  · simpa using plain
  obtain ⟨ok,split_⟩ := Bool.and_eq_true_iff.mp yes
  cases hit : rules[f.proc.decl.name]? <;> simp [hit] at split_
  rename_i c
  have valid : checkSplit f.proc c (context f.proc) total rules = .ok () := by
    cases h : checkSplit f.proc c (context f.proc) total rules with
    | ok => rfl
    | error => rw [h] at split_; contradiction
  exact ((cert.toProgram.excludes cert.quiet valid path body ok entry).2 fault).elim

/-- A policy admitting the root allows a fault instruction only under
an exclusion. The split proof discharges that exclusion on actual
executions, including faults raised within nested workers. -/
theorem Safe.ordinary (cert : Safe p rules total) (selected : Provider.Calls.Selection p root kind)
    (lookup : p.findProc? root = some q) (entered : Entered rules q args)
    (supply : Provider.Supplies p oracle (Replies rules total))
    (ran : Provider.Execution p policy oracle (Machine.frame q args) [] m host result_ mem state) :
    ∃ ok slots, result_ = .returned ok slots ∧ Returns rules q ok slots := by
  have body := List.mem_of_find?_eq_some (Checked.findProc?_eq .. ▸ lookup)
  cases result_ with
  | returned ok slots => exact ⟨ok,slots,rfl,cert.toProgram.returned provided body entered supply ran⟩
  | fault why =>
    obtain ⟨_,_,_,_,path,where_⟩ := ran.fault_site
    have excluded := (selected.prefix_ lookup path).2 _ where_
    exact Bool.false_ne_true ((cert.visible body entered supply path where_).symm.trans excluded) |>.elim

end ViveProofs.Packages.Refinements
