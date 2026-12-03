-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Determinism

/-!
# Relinking the same lexical program

Two graphs validate against the same lexical definitions and public
contracts. For equal initial invocations the required opaque replies
characterize replay. If the two completed trees differ, their lists
of demands share a prefix up to the first differing response at the
same input. Each that follows it belongs to its own execution.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

variable {left right : Checked} {a : Session left σ} {b : Session right σ} {prog : Program}

structure SameInput (a : Session left σ) (b : Session right σ) : Prop where
  name : b.root = a.root
  args : b.args = a.args
  memory : b.mem = a.mem
  state : b.host = a.host

def Session.demand (ctx : Session g σ) (ok : Bool) (result : Slots) (n : Memory) (k : σ) : Demand σ :=
  ⟨ctx.root,ctx.args,ctx.mem,ctx.host,ok,result,n,k⟩

def Session.emits (ctx : Session g σ) (p : Program) :=
  EmitsTree p ctx.root g ctx.policy ctx.oracle ctx.proc ctx.args ctx.mem ctx.host

private theorem Family.common (after_ : Family prog right) (input : SameInput a b) (own : (prog.definition a.root).isSome) :
    b.emits prog ok out n k tree ↔ ProducesTree prog (prog.environment b) a.root a.args a.mem a.host ok out n k tree := by
  rw [Session.emits,←after_.tree_iff b (by rw [input.name]; exact own),input.name,input.args,input.memory,input.state]

theorem Family.relink_iff (original : Family prog left) (after_ : Family prog right) (input : SameInput a b)
    (own : (prog.definition a.root).isSome) (seen : a.emits prog ok out n k tree) :
    b.emits prog ok out n k tree ↔ Meets (prog.environment b) (tree.demands (a.demand ok out n k)) :=
  (after_.common input own).trans ((original.tree_iff a own).mpr seen).replay_iff

theorem Family.comparison (original : Family prog left) (after_ : Family prog right) (input : SameInput a b)
    (own : (prog.definition a.root).isSome) (first : a.emits prog ok out n k tree) (second : b.emits prog bit cells m h result) :
    Compared (a.demand ok out n k) (b.demand bit cells m h) tree result := by
  obtain ⟨_,x⟩ := (original.tree_iff a own).mpr first
  obtain ⟨_,y⟩ := (after_.common input own).mp second
  simpa [Session.demand,input.name,input.args,input.memory,input.state] using x.comparison y

theorem Family.relink_unique (original : Family prog left) (after_ : Family prog right) (input : SameInput a b)
    (own : (prog.definition a.root).isSome) (seen : a.emits prog ok out n k tree)
    (met : Meets (prog.environment b) (tree.demands (a.demand ok out n k)))
    (only : Fixed (prog.environment b) (tree.demands (a.demand ok out n k))) :
    b.emits prog bit cells m h result ↔ bit = ok ∧ cells = out ∧ m = n ∧ h = k ∧ result = tree :=
  (after_.common input own).trans (((original.tree_iff a own).mpr seen).only met only)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
