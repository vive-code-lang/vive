-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption.Physical

/-!
# Carrying an interruption through completed instructions

The physical suffix consumes the actual native or local reply.
A pending descent augments the saved caller stack. An interruption
before that call returns settles the suspended frame according
to its cause.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption

open Core Reference Marked
open Paths (Location Focus Event Walk Active Move)
open Provider (Incident Blocked Interrupted Interrupts)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

def Ended (ctx : Session g σ) (a : Location σ) :=
  Interrupted g ctx.policy ctx.oracle a.frame [] a.mem a.host

def Remaining (ctx : Session g σ) (fuel : Nat) (a : Location σ) :=
  Interrupts g ctx.policy ctx.oracle fuel a.frame [] a.mem a.host

private theorem jump {q : CheckedProc} (fetch : q.code[pc]? = some (.jump j)) :
    Machine.advance g policy ⟨q,pc,s⟩ [] m = .ok (.next ⟨q,j,s⟩ [] m) := by
  simp [Machine.advance,fetch,pure,Except.pure]

theorem prepend (path : Approach policy q m j t pc s)
    (rest : Interrupted g policy oracle ⟨q,j,t⟩ [] m h cause n k) :
    Interrupted g policy oracle ⟨q,pc,s⟩ [] m h cause n k := by
  induction path with
  | here => exact rest
  | jump fetch _ ih =>
    exact .next (.ordinary (jump fetch)) ih
  | op fetch ran _ effect _ ih =>
    have next := Marked.stepOp (p := g) (stack := []) fetch ran
    rw [effect] at next
    exact .next (.ordinary next) ih

theorem advance (path : Approach policy q m j t pc s)
    (run : Interrupts g policy oracle fuel ⟨q,pc,s⟩ [] m h cause n k) :
    ∃ f, f ≤ fuel ∧ Interrupts g policy oracle f ⟨q,j,t⟩ [] m h cause n k := by
  induction path generalizing fuel with
  | here => exact ⟨fuel,by omega,run⟩
  | jump fetch _ ih =>
    obtain ⟨_,lt,later⟩ := run.ordinary (jump fetch)
    obtain ⟨_,le,end_⟩ := ih later
    exact ⟨_,by omega,end_⟩
  | op fetch ran _ effect _ ih =>
    have next := Marked.stepOp (p := g) (stack := []) fetch ran
    rw [effect] at next
    obtain ⟨_,lt,later⟩ := run.ordinary next
    obtain ⟨_,le,end_⟩ := ih later
    exact ⟨_,by omega,end_⟩

theorem worker {a : Location σ} (site : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (xs,parents)))
    (found : Machine.findProc g name = .ok q) (local_ : q.decl.nativeLeaf.isSome = false)
    (issue : Interrupted g ctx.policy ctx.oracle (Machine.frame q xs) [] a.mem a.host cause n k) :
    Ended ctx a cause (cause.settle [Provider.save a.frame args parents y z] n) k :=
  Interrupted.next (.ordinary (Marked.stepCall site prep found local_)) (issue.under [_])

private theorem reply {a : Location σ} (site : a.proc.code[a.pc]? = some (.step (.call name ts args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (xs,parents)))
    (answered : Response ctx name xs a.mem a.host bit out b state body)
    (tail : Interrupted g ctx.policy ctx.oracle (ParallelReturn.resumeCaller (Provider.save a.frame args parents y z) bit out)
      [] b state cause n k) : Ended ctx a cause n k := by
  cases answered with
  | worker found local_ run =>
    exact Interrupted.next (.ordinary (Marked.stepCall site prep found local_)) (tail.resumed run.history.execution)
  | native found leaf response =>
    exact Interrupted.next (.foreign (.dispatch site prep found leaf response)) tail

theorem through (move : Paths.Action ctx a e b) (issue : Ended ctx b cause n k) :
    Ended ctx a cause (cause.settle (suspended a e) n) k := by
  cases move with
  | enter fetch prep found local_ =>
    rw [suspended_enter fetch prep]
    exact worker fetch prep found local_ issue
  | reply fetch prep response =>
    simp only [suspended,Incident.settle_nil]
    exact reply fetch prep response issue
  | op fetch ran _ =>
    simp only [suspended,Incident.settle_nil]
    exact Interrupted.next (.ordinary (Marked.stepOp fetch ran)) issue

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Interruption
