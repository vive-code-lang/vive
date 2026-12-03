-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Selection
import Vive.Core.Reference.Library.Execution

/-! Replay one invocation from a concurrent call tree on an
    arbitrary memory. A native port retains the exact operands,
    status and physical writes of a response in the real tree. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Provider (Execution Invocation)
open Machine (advance)
variable {d : Hosted.Driver σ} {o : Observe α}

def Quiet (o : Observe α) := ∀ op slots m out, portable op → o.operation op slots m out = []

def port (d : Hosted.Driver σ) (o : Observe α) : Provider.Oracle (List α) :=
  fun leaf args mem xs response ys =>
    ∃ decl raw h out k, decl.nativeLeaf = some leaf ∧ d decl args raw h = .ok (some out,k) ∧
      response = onto mem out ∧ ys = xs ++ o.answer decl args raw out

theorem Eval.replay (scope : ready p names) (quiet : Quiet o) (inside : Position names f)
    (run : Eval o d p policy f log tag out) (m : Memory) (xs : List α) :
    Execution p policy (port d o) f [] m xs (.returned tag out) m (xs ++ log) := by
  induction run generalizing xs with
  | @ret f tag site =>
    rw [List.append_nil]
    exact .stop (.ordinary (by simp [Machine.advance,site,pure,Except.pure]))
  | jump site _ ih =>
    have bound := of_decide_eq_true (inside.valid site)
    exact .next (.ordinary (by simp [Machine.advance,site,pure,Except.pure])) (ih ⟨inside.1,bound⟩ xs)
  | op loc act _ ih =>
    have site := inside.found loc
    obtain ⟨allow,more⟩ := inside.edge site
    have use_ := act.accepted allow
    rw [quiet _ _ _ _ use_,List.nil_append]
    have next_ := act.portable (n := m) use_
    exact .next (.ordinary (Library.advance_step site next_)) (ih (more _ _) xs)
  | refused site test _ ih =>
    exact .next (.ordinary (by simp [Machine.advance,site,test,bind,Except.bind,pure,Except.pure]))
      (ih ((inside.edge site).2 false _) xs)
  | call site prepared found plain body tail child rest =>
    rename_i name ts args ws y n actual parents callee log tag res more ok slots f
    obtain ⟨accept,after⟩ := inside.edge site
    have called := child (enter scope (List.contains_iff_mem.mp accept) found plain) xs
    rw [←List.append_assoc]
    refine (Execution.invoked site prepared found).mpr ⟨.returned tag res,m,xs++log,?_,rest (after _ _) _⟩
    simp only [Invocation,Option.isNone_iff_eq_none.mp plain]
    exact called
  | foreign site prepared found native sent tail ih =>
    rename_i name ts args ws y n actual parents callee leaf original h result k zs ok slots f
    let post := xs ++ o.answer callee.decl actual original result
    have call : Invocation p policy (port d o) callee actual m xs (.returned result.ok result.slots) m post := by
      rw [Invocation,native]
      exact ⟨onto m result,⟨_,_,_,_,_,native,sent,rfl,rfl⟩,rfl,rfl⟩
    rw [←List.append_assoc]
    exact (Execution.invoked site prepared found).mpr ⟨_,_,_,call,ih ((inside.edge site).2 _ _) post⟩
  | fork site _ _ _ _ _ _ _ _ _ =>
    obtain ⟨_,_,step⟩ := fork_at site
    cases (inside.edge step).1

theorem Selection.replay (region : Selection p name) (found : Machine.findProc p name = .ok q)
    (plain : q.decl.nativeLeaf.isNone) (quiet : Quiet o)
    (run : Eval o d p policy (Machine.frame q args) log tag out) (mem : Memory) :
    Execution p policy (port d o) (Machine.frame q args) [] mem [] (.returned tag out) mem log :=
  run.replay region.check quiet (enter region.check region.member found plain) mem []

end Vive.Core.Reference.Interleaving.CallTree
