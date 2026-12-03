-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Whole
import ViveProofs.Divergence.Jumps

/-! Alignment compares control flow in each direction. To retain both
    comparisons after a foreign call, fix the reply observed in that one
    step. Each subsequent call can choose a fresh reply. -/
namespace ViveProofs.Divergence
open Vive.Core Reference Reference.Machine Vive.Compiler.Correspondence.Alignment

private def pin (oracle : Provider.Oracle σ) (reply : Option Effect) : Provider.Oracle σ :=
  fun leaf args m start out host => oracle leaf args m start out host ∧ some out = reply

private theorem pinned (step : Provider.Step p policy oracle f ks m start next host) :
    ∃ reply, Provider.Step p policy (pin oracle reply) f ks m start next host := by
  cases step with
  | ordinary h => exact ⟨none, .ordinary h⟩
  | foreign call =>
    cases call with
    | dispatch site prepared callee native ran =>
      exact ⟨_, .foreign (.dispatch site prepared callee native ⟨ran, rfl⟩)⟩

private theorem forget (step : Provider.Step p policy (pin oracle reply) f ks m start next host) :
    Provider.Step p policy oracle f ks m start next host := by
  cases step with
  | ordinary h => exact .ordinary h
  | foreign call =>
    cases call with
    | dispatch site prepared callee native ran =>
      exact .foreign (.dispatch site prepared callee native ran.1)

private theorem unique (left : Provider.Step p policy (pin oracle reply) f ks m start next host)
    (right : Provider.Step p policy (pin oracle reply) f ks m start other host) : next = other := by
  cases left with
  | ordinary ran =>
    cases right with
    | ordinary ran' => exact Except.ok.inj (ran.symm.trans ran')
    | foreign call => exact (call.no_ordinary _ _ ran).elim
  | foreign call =>
    cases right with
    | ordinary ran => exact (call.no_ordinary _ _ ran).elim
    | foreign call' =>
      cases call with
      | dispatch site prepared _ _ ran =>
        cases call' with
        | dispatch site' prepared' _ _ ran' =>
          cases Option.some.inj (site.symm.trans site')
          cases Option.some.inj (Except.ok.inj (prepared.symm.trans prepared'))
          cases Option.some.inj (ran.2.trans ran'.2.symm)
          rfl

/-- Match one action after skipping each side's unconditional jumps. Both
    certificates relate the successors, so the next action can start from
    the very same pair, even when the provider can return several replies. -/
theorem matchProductive (forward : Certificate p q root) (backward : Certificate q p root)
    (here : Site p q forward.names a b i j) (there : Site q p backward.names b a j i)
    (leftStack : Stack p q forward.names a b ks ls) (rightStack : Stack q p backward.names b a ls ks)
    (ran : Provider.Step p policy oracle ⟨a,head a i,s⟩ ks m start next host)
    (action : Action a (head a i)) :
    ∃ other, Provider.Step q policy oracle ⟨b,head b j,s⟩ ls m start other host ∧
      Related p q forward.names next other ∧ Related q p backward.names other next := by
  have left := siteSkip here a.code.size
  have right := siteSkip there b.code.size
  obtain ⟨reply, selected⟩ := pinned ran
  obtain ⟨other, step, out⟩ := left.advance forward.lookup leftStack selected action
  obtain ⟨returned, replay, back⟩ := right.advance backward.lookup rightStack step (actionTarget left action)
  cases unique selected replay
  exact ⟨other, forget step, out, back⟩

open Vive.Compiler.Correspondence in
theorem alignedEntry (forward : Alignment.Certificate p q root) (backward : Alignment.Certificate q p root)
    (local_ : (q.findProc? root).any (·.decl.nativeLeaf.isNone) = true)
    (before : p.findProc? root = some a) (after : q.findProc? root = some b) (args : Slots) :
    Site p q forward.names a b 0 0 ∧ Site q p backward.names b a 0 0 ∧
      entrySlots a args = entrySlots b args := by
  have left : Alignment.Body p q forward.names a b := by
    simpa [Covered, -Checked.findProc?_eq, before, after] using forward.lookup root forward.rootMem
  have right : Alignment.Body q p backward.names b a := by
    simpa [Covered, -Checked.findProc?_eq, before, after] using backward.lookup root backward.rootMem
  have entered : b.decl.nativeLeaf = none := by
    simpa only [after, Option.any_some, Option.isNone_iff_eq_none] using local_
  exact ⟨left.enter (left.header.2.1.trans entered), right.enter entered, Link.entrySlots_eq left.header.1 args⟩

open Vive.Compiler.Correspondence in
/-- A whole-program certificate enters the same argument frame in both
    graphs, with a pair of sites at the original entry instructions. -/
theorem pairedEntry {validation : Selection.Validation src linked graph named root}
    (v : Whole.Certificate catalog validation)
    (before : v.meaning.findProc? root = some a) (after : graph.findProc? root = some b) (args : Slots) :
    Site v.meaning graph v.forward.names a b 0 0 ∧ Site graph v.meaning v.backward.names b a 0 0 ∧
      entrySlots a args = entrySlots b args :=
  alignedEntry v.forward v.backward validation.local_ before after args

end ViveProofs.Divergence
