-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Product
import Vive.Core.SSA.Assembly
namespace Vive.Compiler.Service
open Core
private theorem declined (q : CheckedProc) :
    q.declineAssembly.decl.isPrivate = q.decl.isPrivate ∧ q.declineAssembly.decl.args = q.decl.args ∧
    q.declineAssembly.decl.capabilities = q.decl.capabilities ∧ q.declineAssembly.decl.liveOnExit = q.decl.liveOnExit := by
  unfold CheckedProc.declineAssembly
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem entryWithGrants (found : entry graph = .ok (root,g)) :
    entry graph.declineAssembly = .ok (root.declineAssembly,g) := by
  unfold entry Checked.procedure at *
  rw [Checked.declined_find]
  cases site : graph.findProc? "main" with
  | none => rw [site] at found; cases found
  | some q =>
    obtain ⟨privacy,args,caps,outputs⟩ := declined q
    simp only [site,Option.map,Option.elim,bind,Except.bind,pure,Except.pure,
      Proc.withHostExit_eq,privacy,args,caps,outputs] at found ⊢
    split at found <;> try contradiction
    rename_i p1
    split at found <;> try contradiction
    rename_i p2
    split at found <;> try contradiction
    rename_i p3
    split at found <;> try contradiction
    rename_i output h
    cases found
    simp only [p1,p2,p3,h,Bool.false_eq_true,↓reduceIte]
/-- The reference preflight and the generated caller derive their
    initial grants from the same declaration. -/
theorem Product.sameGrants (c : Product p trusted opts) :
    entry c.graph.declineAssembly = .ok (c.workers.root.declineAssembly,c.workers.grants) :=
  entryWithGrants (preparation c.issued).1

end Vive.Compiler.Service
