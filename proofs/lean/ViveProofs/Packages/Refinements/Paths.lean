-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Refinements.Edges
import ViveProofs.Packages.Refinements.Execution

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Reference
abbrev Totals := Std.HashSet String

def certain (q : CheckedProc) := q.code.all (fun ins => !(ins matches .ret false))
def consistent (p : Checked) (total : Totals) := p.procs.all fun q => !total.contains q.decl.name || certain q

private theorem actual {p : Checked} {q : CheckedProc} {pc : Nat} (ok : consistent p total)
    (decl : total.contains name) (found : p.procs.find? (·.decl.name == name) = some q)
    (ret : q.code[pc]? = some (.ret yes)) : yes = true := by
  have h := List.all_eq_true.mp ok q (List.mem_of_find?_eq_some found)
  simp [named found,decl] at h
  obtain ⟨within,at_⟩ := Array.getElem?_eq_some_iff.mp ret
  have status := Array.all_eq_true.mp h _ within
  rw [at_] at status
  cases yes <;> first | rfl | contradiction

def Replies (rules : Refinement.Contracts) (total : Totals) : Provider.Supply :=
  fun d xs ok zs => Domain rules d.name "entry" xs →
    Domain rules d.name (direction ok) zs ∧ (total.contains d.name → ok = true)

theorem provided : Provides rules (Replies rules total) := fun _ _ _ _ given domain => (given domain).1

variable {p : Checked} {q : CheckedProc} {total : Totals}
    (cert : Program p rules) (checked : consistent p total)
include cert checked

theorem Program.trace (path : Provider.History p policy (Replies rules total) q init pc s)
    (body : q ∈ p.procs) (schedule : q.code.all possible) (entry : Entered rules q init) :
    Path q total rules (context q) pc := by
  induction path with
  | entry => exact Vive.ControlFlow.Path.entry
  | jump _ site ih => exact (ih body schedule entry).jump site
  | op prior site ran ih =>
    exact (ih body schedule entry).operation (cert.sources provided prior body entry)
      cert.ranges (cert.frame body prior) prior.toRaw site ran
  | scheduled _ site seen ih => exact (ih body schedule entry).scheduled schedule site seen
  | denied _ site allowed ih => exact (ih body schedule entry).denied site (Provider.mayDeny allowed)
  | windowRefused _ site _ ih => exact Path.call (ok := false) (ih body schedule entry) site (by simp)
  | call _ site _ found _ ret ih _ =>
    exact (ih body schedule entry).call site (fun yes _ => actual checked yes found ret)
  | native prior site prep found _ given ih =>
    have here := cert.entersChild provided prior body entry site prep found
    have status := (given (enters.mp here)).2
    rw [named found] at status
    exact (ih body schedule entry).call site (fun yes _ => status yes)

/-- A split implementation cannot reach its checked-failure continuation
when the incoming words satisfy the declared domains. -/
theorem Program.excludes (check : checkSplit q c (context q) total rules = .ok ())
    (path : Provider.History p policy (Replies rules total) q init pc s)
    (body : q ∈ p.procs) (schedule : q.code.all possible) (entry : Entered rules q init) :
    pc < q.code.size ∧ q.code[pc]? ≠ some .fault :=
  split_iff.mp check pc (cert.trace checked path body schedule entry)

end ViveProofs.Packages.Refinements
