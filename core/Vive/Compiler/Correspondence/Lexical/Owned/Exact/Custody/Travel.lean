-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody.Ledger

/-!
# Extending the reached prefix at an exact stack

The same outer frames remain in place through silent instructions
and completed replies. Descending starts a new invocation with
the current arguments, memory and host state.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody

open Core Reference
open Paths (Location Focus Event)
open Interruption (Stack Origin Pending)
open Reference.Ownership (Asset)
open Destruction (Inventory)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

private theorem passed (pre : Reached ctx ⟨q,pc,s⟩ ks m h) (path : Approach ctx.policy q m dst t pc s) :
    Reached ctx ⟨q,dst,t⟩ ks m h := by
  induction path with
  | here => exact pre
  | jump site _ ih =>
    exact ih (pre.next (.ordinary (by simp [Machine.advance,site,pure,Except.pure])))
  | op site ran _ same _ ih =>
    have next := pre.next (.ordinary (Marked.stepOp site ran))
    rw [same] at next
    exact ih next

theorem Situated.advance (pos : Situated ctx entry a ks) (path : Approach ctx.policy a.proc a.mem j t a.pc a.slots) :
    Situated ctx entry (a.advance j t) ks :=
  ⟨pos.start,passed pos.now path⟩

theorem Situated.enter {a : Location σ} (pos : Situated ctx entry a ks)
    (site : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (xs,parents))) (found : Machine.findProc g name = .ok q)
    (local_ : q.decl.nativeLeaf.isSome = false) :
    Situated ctx (.start name xs a.mem a.host) (.start name xs a.mem a.host q) (Provider.save a.frame args parents y z :: ks) := by
  have pre := pos.now.next (.ordinary (Marked.stepCall site prep found local_))
  exact ⟨⟨q,pre⟩,pre⟩

theorem Situated.reserve {a : Location σ} (pos : Situated ctx entry a ks) (credit : Funding ctx)
    (site : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (xs,parents))) (found : Machine.findProc g name = .ok q)
    (local_ : q.decl.nativeLeaf.isSome = false) :
    reserved entry ⟨a.expose p,.procedure name,xs⟩ = stock (Provider.save a.frame args parents y z) :=
  reserved_data credit pos.start (pos.enter site prep found local_).now

theorem Situated.reply {a : Location σ} (pos : Situated ctx entry a ks)
    (site : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (xs,parents))) (response : Response ctx name xs a.mem a.host bit out n k tree) :
    Situated ctx entry (a.replied (if bit then y else z)
      (restoreArgs (moveArgs a.slots args) args (restoreParents parents out)) (answer name xs bit out) n k) ks := by
  refine ⟨pos.start,?_⟩
  cases response with
  | native hit leaf ran => exact pos.now.next (.foreign (.dispatch site prep hit leaf ran))
  | worker hit ordinary run =>
    exact resumed run.history (pos.now.next (.ordinary (Marked.stepCall site prep hit ordinary)))

theorem Situated.op {op : Op} {a : Location σ} (pos : Situated ctx entry a ks) (site : a.proc.code[a.pc]? = some (.step op y z))
    (ran : runOp ctx.policy a.slots a.mem op = .ok e) :
    Situated ctx entry (a.replied (if e.ok then y else z) e.slots r e.mem a.host) ks :=
  ⟨pos.start,pos.now.next (.ordinary (Marked.stepOp site ran))⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody
