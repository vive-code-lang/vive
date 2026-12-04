-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Refinements.Program
import Vive.Core.Reference.Provider.Execution

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Reference Optimization.WordFacts.Physical
variable {p : Checked} {q : CheckedProc} {start : Slots} (cert : Program p rules) (host : Provides rules grant)
include cert host

/-- A call establishes its child's entry domain using the parent
prefix. The child's own history then establishes the domain on
the particular exit it took. This includes recursive calls. -/
theorem Program.covered (path : Provider.History p policy grant q start pc s)
    (body : q ∈ p.procs) (entry : Entered rules q start) : Covered q rules cert.plan pc s := by
  induction path with
  | entry =>
    obtain ⟨t⟩ := (cert.body _ body).sources
    exact t.before entry
  | jump _ site ih => exact (ih body entry).step (.plain site)
  | op _ site raw ih => exact (ih body entry).step (.instruction site raw)
  | scheduled _ site seen ih => exact (ih body entry).step (.protocol site seen)
  | denied _ site permitted ih => exact (ih body entry).step (.denial site (Provider.mayDeny permitted))
  | windowRefused _ site _ ih => exact (ih body entry).step (.preflight site)
  | call prior site prep found inner exits ih child =>
    have kept := ih body entry
    have here := cert.callee body prior kept.sources site prep found
    have mem := List.mem_of_find?_eq_some found
    have received := cert.finish mem inner (child mem here).sources exits
    unfold Returns at received
    rw [named found] at received
    exact kept.step
      (.reply site (CallFrame.returned_frame cert.valid prep found (CallFrame.suppliedVisit cert.valid inner) exits) received)
  | native prior site prep found leaf given ih =>
    have kept := ih body entry
    have here := enters.mp (cert.callee body prior kept.sources site prep found)
    have issued := host _ _ _ _ given here
    rw [named found] at issued
    exact kept.step (.reply site (CallFrame.native_frame cert.valid found leaf) issued)

theorem Program.sources (path : Provider.History p policy grant q start pc s)
    (body : q ∈ p.procs) (entry : Entered rules q start) : Sources q rules pc s :=
  (cert.covered host path body entry).sources

theorem Program.entersChild (path : Provider.History p policy grant q start pc s)
    (body : q ∈ p.procs) (entry : Entered rules q start)
    (site : q.code[pc]? = some (.step (.call name ts ids ws) y n))
    (prep : prepareCall s ids ws = .ok (some (xs,parents))) (found : p.procs.find? (·.decl.name == name) = some child) :
    Entered rules child (entrySlots child xs) :=
  cert.callee body path (cert.sources host path body entry) site prep found

theorem Program.exits (path : Provider.History p policy grant q start pc s)
    (body : q ∈ p.procs) (entry : Entered rules q start) (ret : q.code[pc]? = some (.ret ok)) :
    Returns rules q ok s :=
  cert.finish body path (cert.sources host path body entry) ret

theorem Program.saved (path : Provider.SavedPath p policy grant q initial worker start stack)
    (body : q ∈ p.procs) (entry : Entered rules q initial) : worker ∈ p.procs ∧ Entered rules worker start := by
  induction path with
  | root => exact ⟨body,entry⟩
  | push _ visit site prep found _ ih =>
    exact ⟨List.mem_of_find?_eq_some found,cert.entersChild host visit ih.1 ih.2 site prep found⟩

theorem Program.prefix_ (body : q ∈ p.procs) (entry : Entered rules q xs)
    (given : Provider.Supplies p oracle grant)
    (ran : Provider.Prefix p policy oracle q xs m u f stack mem v) :
    ∃ init, f.proc ∈ p.procs ∧ Entered rules f.proc init ∧ Provider.History p policy grant f.proc init f.pc f.slots := by
  obtain ⟨init,path,move⟩ := ran.current given
  obtain ⟨at_,good⟩ := cert.saved host path body (enters.mpr entry)
  exact ⟨init,at_,good,move⟩

theorem Program.returned (body : q ∈ p.procs) (entry : Entered rules q xs)
    (given : Provider.Supplies p oracle grant)
    (ran : Provider.Execution p policy oracle (Machine.frame q xs) [] m u (.returned yes slots) mem v) :
    Returns rules q yes slots := by
  obtain ⟨pc,move,site⟩ := ran.history given
  exact cert.exits host move body (enters.mpr entry) site

end ViveProofs.Packages.Refinements
