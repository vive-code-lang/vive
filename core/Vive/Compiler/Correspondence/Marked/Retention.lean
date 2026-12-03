-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Replies
import Vive.Core.Native.Transfers.Retention

/-!
# Retained inputs in a selected graph

An allocated caller can reuse the original scalar home when the
callee preserves its value. Private operations similarly retain a
view throughout a continuation. The transfer reader checks recursive
forwarding. A native leaf can run independently of the retained role
when its operands exclude that role at every reached forwarding site.
-/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference Native.Transfers Analysis.Reachable

private def closed (p : Checked) := p.procs.all (·.decl.nativeLeaf.isNone)

private def immutableInput (p : Checked) (name : String) (i : Nat) :=
  ((p.findProc? name).bind fun q => q.decl.args[i]?).any fun s => s.live && (s.ty matches .word | .host _)

private def internal (p : Checked) (i : Nat) : Instr → Bool
  | .step (.call name _ args _) .. => !args.contains i || (p.findProc? name).any (·.decl.nativeLeaf.isNone)
  | _ => true

private def independent (p : Checked) (f : Formal) :=
  (p.findProc? f.1).any fun q => q.decl.nativeLeaf.isNone && q.code.all (internal p f.2)

/-- Check physical retention of a formal throughout its forwarding graph. -/
def preservesInput (p : Checked) (name : String) (i : Nat) :=
  match reachableFromRoots [(name,i)] (children p) with
  | .error _ => false
  | .ok ps => closed p || ps.all (independent p)

private theorem verified (kept : preservesInput p name i) :
    ∃ c : Retention p [(name,i)], closed p ∨ c.claims.all (independent p) := by
  unfold preservesInput at kept
  split at kept
  · contradiction
  · rename_i ps eq
    exact ⟨⟨ps,eq⟩,Bool.or_eq_true_iff.mp kept⟩

def Scope.retains (scope : Scope) (name : String) (n i : Nat) :=
  match scope with
  | none => false
  | some p => i < n && immutableInput p name i && closed p &&
    (reachableFromRoots [(name,i)] (children p)).isOk

private theorem localOnly (all_ : closed p) (found : p.findProc? name = some q) : q.decl.nativeLeaf = none := by
  rw [Checked.findProc?_eq] at found
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp all_ _ (List.mem_of_find?_eq_some found))

private theorem targetLocal (kept : preservesInput p name i) (target : Machine.findProc p name = .ok q) :
    q.decl.nativeLeaf = none := by
  have found : p.findProc? name = some q := by simpa using Provider.resolved target
  obtain ⟨c,all_ | safe⟩ := verified kept
  · exact localOnly all_ found
  have own := List.all_eq_true.mp safe _ (c.seed (List.mem_cons_self ..))
  simp [-Checked.findProc?_eq,independent,found] at own
  exact own.1

private theorem covers (c : Retention p seeds) (safe : closed p ∨ c.claims.all (independent p)) :
    c.Covers supplied := by
  intro n i q pc name types args windows yes no callee leaf claim found site passed callee_ native
  rcases safe with all_ | safe
  · rw [localOnly all_ callee_] at native
    contradiction
  have local_ := List.all_eq_true.mp safe _ claim
  simp only [independent,found,Option.any,Bool.and_eq_true] at local_
  have here := Array.all_eq_true'.mp local_.2 _ (Array.mem_of_getElem? site)
  simp [-Checked.findProc?_eq,internal,passed,callee_,native] at here

variable {scope : Scope}

theorem Scope.nativeUntracked (holds : scope.Includes p) (target : Machine.findProc p name = .ok q)
    (leaf : q.decl.nativeLeaf = some provider) : scope.retains name n i = false := by
  rcases holds with rfl | rfl
  · rfl
  · have open_ : ¬closed p := by intro h; rw [localOnly h (by simpa using Provider.resolved target)] at leaf; contradiction
    simp [Scope.retains,open_]

theorem History.retainsInput (run : History p policy oracle q 0 (entrySlots q actual) m h trace bit slots mem host)
    (target : Machine.findProc p name = .ok q) (kept : preservesInput p name i)
    (bound : i < actual.size) : slots[i]! = actual[i]! := by
  obtain ⟨c,safe⟩ := verified kept
  have supply : Provider.Supplies p oracle (fun _ _ _ _ => True) := by unfold Provider.Supplies; intros; trivial
  obtain ⟨_,seen,_⟩ := Provider.Execution.history supply run.execution
  have eq := c.keptWith (covers c safe) seen (c.seed (List.mem_cons_self ..)) (by simpa using Provider.resolved target)
  rw [CallInventory.value_eq_join,eq,entrySlots,Array.getElem?_append_left bound,←CallInventory.value_eq_join]

theorem Scope.preserved (holds : scope.Includes p) (target : Machine.findProc p name = .ok q)
    (run : History p policy oracle q 0 (entrySlots q actual) m h trace bit slots mem host)
    (kept : scope.retains name actual.size i) : slots[i]! = actual[i]! := by
  rcases holds with rfl | rfl
  · contradiction
  simp only [Scope.retains,Bool.and_eq_true,decide_eq_true_eq] at kept
  obtain ⟨⟨⟨bound,_⟩,all_⟩,reached⟩ := kept
  refine run.retainsInput target ?_ bound
  unfold preservesInput
  cases path : reachableFromRoots [(name,i)] (children p) with
  | error _ => rw [path] at reached; contradiction
  | ok _ => simp [all_]

def Exchange.retains (r : Exchange) (p : Checked) :=
  ∀ name i, r.name = .procedure name → preservesInput p name i → i < r.args.size → r.returned[i]! = r.args[i]!

private theorem localEffect (member : r ∈ effects q op slots out) : r.retains p := by
  rcases List.mem_append.mp member with release | item
  · unfold releases at release
    cases chosen : releaseAt q op <;> simp [chosen] at release
    subst r
    intro name i impossible
    cases impossible
  · rcases interaction_kind item with text | item
    · intro name i impossible
      rw [text] at impossible
      cases impossible
    unfold items at item
    split at item
    · simp only [List.mem_singleton] at item
      subst r
      intro name i impossible
      cases impossible
    · contradiction

theorem Observes.retainsInputs (seen : Observes p policy oracle q pc slots m h calls point n k) :
    ∀ x ∈ calls, x.retains p := by
  induction seen with
  | ret | release | request | text | item => simp
  | jump _ _ ih | denied _ _ _ ih => exact ih
  | op _ _ _ ih =>
    intro x member
    exact (List.mem_append.mp member).elim localEffect (ih x)
  | call _ _ target _ body _ _ ih =>
    intro x member
    rcases List.mem_cons.mp member with rfl | later
    · intro name i eq keep bound
      cases Target.procedure.inj eq
      exact History.retainsInput body target keep bound
    · exact ih x later
  | native _ _ target leaf _ _ ih =>
    intro x member
    rcases List.mem_cons.mp member with rfl | later
    · intro name i eq keep
      cases Target.procedure.inj eq
      rw [targetLocal keep target] at leaf
      contradiction
    · exact ih x later

end Vive.Compiler.Correspondence.Marked
