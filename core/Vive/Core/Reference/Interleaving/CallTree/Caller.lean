-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Cut

/-! Two forms of serial replay. A checked ordinary closure
    can replay its storage effects directly. A single
    caller can instead use completed child invocations
    as its provider boundary, including forked workers. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame Continuation)
open ParallelReturn (resumeCaller)
open Scheduler (Activation Task World)
open Vive.Memory (Interleave)
variable {d : Hosted.Driver σ} {o : Observe α}

open Provider (Oracle Execution)
open Machine (findProc)
variable {load : σ → τ} {q : CheckedProc}

theorem Selection.serialized (select_ : Selection p name serial) (found : findProc p name = .ok q)
    (plain : q.decl.nativeLeaf = none) (actual : Returned d load p policy q args m h out k) :
    Execution p policy (projectedOracle d load) (Machine.frame q args) [] m h (.returned out.ok out.slots) out.mem k := by
  obtain ⟨log,tree,chain⟩ := actual
  apply tree.redirect (names := select_.names) _ (enter select_.check select_.member found (by simp [plain])) chain
  intro name q mem found
  cases nat : q.decl.nativeLeaf with
  | none => exact .inl ⟨found,rfl,(enter (args := #[]) select_.check mem found (by simp [nat])).1⟩
  | some leaf =>
    refine .inr ⟨_,_,found,nat,fun _ _ _ _ _ h => ⟨q.decl,nat,?_⟩⟩
    simpa [ResultOf,nat] using h

-- Lean 4.19 omits a reference count increment when fusing the nested
-- update with the projection of the same name into the new native leaf.
@[noinline] private def externDecl (d : Proc) := {d with nativeLeaf := some (.external d.name)}

def stub (q : CheckedProc) := {q with decl := externDecl q.decl}
def boundary (p : Checked) := {p with procs := p.procs.map stub}

/-- Share one graph of procedure stubs across a caller's path checks. -/
abbrev Boundary (p : Checked) := {graph : Checked // graph = boundary p}

@[inline] def Boundary.read {α : Checked → Type} (view : Boundary p) (f : (graph : Checked) → α graph) :
    α (boundary p) :=
  view.property ▸ f view.val

def names (p : Checked) := p.procs.map (·.decl.name)
def linear (p : Checked) (q : CheckedProc) := body (names p) q serial

def cut (d : Hosted.Driver σ) (load : σ → τ) (p : Checked) (policy : RunPolicy) : Oracle τ :=
  fun leaf args m h out k => ∃ name q, leaf = .external name ∧ findProc p name = .ok q ∧
    ResultOf d load p policy q args m h out k

theorem cut_at (loc : findProc p name = .ok q) (plain : q.decl.nativeLeaf = none) :
    cut d load p policy (.external name) args m h out k ↔ Returned d load p policy q args m h out k := by
  simp [cut,loc,ResultOf,plain]

private theorem find_stub (loc : findProc p name = .ok q) : findProc (boundary p) name = .ok (stub q) := by
  have original := Provider.resolved loc
  simp only [findProc,Checked.findProc?_eq,boundary,List.find?_map]
  change (match (List.find? (fun q => q.decl.name == name) p.procs).map stub with
    | some q => Except.ok q | none => throw _) = _
  rw [original]; rfl

theorem Returned.caller (here : linear p q) (actual : Returned d load p policy q args m h out k) :
    Execution (boundary p) policy (cut d load p policy) (Machine.frame q args) [] m h
      (.returned out.ok out.slots) out.mem k := by
  obtain ⟨log,tree,chain⟩ := actual
  have init : Position (names p) (Machine.frame q args) serial := ⟨here,of_decide_eq_true (Bool.and_eq_true_iff.mp here).1⟩
  apply tree.redirect _ init chain
  intro name q _ loc
  have eq : q.decl.name = name := by simpa using List.find?_some (Provider.resolved loc)
  exact .inr ⟨_,.external name,find_stub loc,by simp [stub,externDecl,eq],fun _ _ _ _ _ out => ⟨_,_,rfl,loc,out⟩⟩

end Vive.Core.Reference.Interleaving.CallTree
