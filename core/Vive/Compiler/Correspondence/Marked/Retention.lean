-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Replies
import Vive.Core.Native.Transfers.Retention

/-!
# Retained scalar inputs in a selected graph

An allocated caller may pass the original scalar home instead of a
snapshot when the callee preserves its value. Reuse the transfer
reader's transitive check, including recursive forwarding. For a graph
entirely made of Core procedures the provider premise of that check is
vacuous. A successful check lets the original scalar keep its symbolic
name across the call.
-/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference Native.Transfers Analysis.Reachable

private def closed (p : Checked) := p.procs.all (·.decl.nativeLeaf.isNone)

private def scalarInput (p : Checked) (name : String) (i : Nat) :=
  ((p.findProc? name).bind fun q => q.decl.args[i]?).any fun s => s.live && s.ty == .word

def Scope.retains (scope : Scope) (name : String) (n i : Nat) :=
  match scope with
  | none => false
  | some p => i < n && scalarInput p name i && closed p &&
    (reachableFromRoots [(name,i)] (children p)).isOk

private theorem localOnly (all_ : closed p) (target : Machine.findProc p name = .ok q) :
    q.decl.nativeLeaf = none :=
  Option.isNone_iff_eq_none.mp (List.all_eq_true.mp all_ _ (List.mem_of_find?_eq_some (Provider.resolved target)))

private theorem supplies (all_ : closed p) : Provider.Supplies p oracle supply := by
  intro _ _ _ target leaf
  rw [localOnly all_ target] at leaf
  contradiction

variable {scope : Scope}

theorem Scope.nativeUntracked (holds : scope.Includes p) (target : Machine.findProc p name = .ok q)
    (leaf : q.decl.nativeLeaf = some provider) : scope.retains name n i = false := by
  rcases holds with rfl | rfl
  · rfl
  · have open_ : ¬closed p := by intro h; rw [localOnly h target] at leaf; contradiction
    simp [Scope.retains, open_]

theorem Scope.preserved (holds : scope.Includes p) (target : Machine.findProc p name = .ok q)
    (run : History p policy oracle q 0 (entrySlots q actual) m h trace bit slots mem host)
    (kept : scope.retains name actual.size i) : slots[i]! = actual[i]! := by
  rcases holds with rfl | rfl
  · contradiction
  simp only [Scope.retains, Bool.and_eq_true, decide_eq_true_eq] at kept
  obtain ⟨⟨⟨bound,_⟩,all_⟩,found⟩ := kept
  cases checked : reachableFromRoots [(name,i)] (children p) with
  | error why => rw [checked] at found; contradiction
  | ok ps =>
    let keep : Retention p [(name,i)] := ⟨ps,checked⟩
    obtain ⟨pc,seen,_⟩ := Provider.Execution.history (supplies (supply := keep.supply) all_) run.execution
    have eq := keep.kept seen (keep.seed (List.mem_cons_self ..)) (by simpa using Provider.resolved target)
    rw [CallInventory.value_eq_join,eq,entrySlots,Array.getElem?_append_left bound,←CallInventory.value_eq_join]

end Vive.Compiler.Correspondence.Marked
