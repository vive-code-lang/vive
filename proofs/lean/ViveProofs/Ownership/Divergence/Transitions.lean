-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Divergence.Caller
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Infinite
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Prefixes

/-!
# Instruction segments of lexical transitions

Each response or descent consumes a nonempty finite segment of the
physical execution. Completing a helper restores its caller with
the actual returned slots and current memory and host state.
-/
namespace ViveProofs.Ownership.Divergence
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical.Owned.Exact
open ViveProofs.Divergence (Configuration Advances Segment Diverges)
variable {g : Checked} {ctx : Session g σ} {prog : Lexical.Owned.Exact.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}


def config (a : Paths.Location σ) (ks : List Machine.Continuation) : Configuration σ := ⟨a.frame,ks,a.mem,a.host⟩

def saved (a : Paths.Location σ) (args : List Nat) (parents : List (Nat × ByteView)) (y z : Nat) : Machine.Continuation :=
  ⟨⟨a.proc,a.pc,moveArgs a.slots args⟩,args,parents,y,z⟩

def Busy (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) : Paths.Unbounded σ :=
  fun name args m h => ∃ q, Machine.findProc g name = .ok q ∧ q.decl.nativeLeaf.isSome = false ∧
    Diverges g policy oracle ⟨Machine.frame q args,[],m,h⟩

def Forever (p : Lexical.Owned.Exact.Program) (ctx : Session g σ) :=
  Paths.Diverges p (p.environment ctx) (Busy g ctx.policy ctx.oracle)

theorem approach (path : Approach policy q m dst t pc s) (ks : List Machine.Continuation) :
    Segment g policy oracle ⟨⟨q,pc,s⟩,ks,m,h⟩ ⟨⟨q,dst,t⟩,ks,m,h⟩ := by
  induction path with
  | here => exact .nil
  | jump fetch _ ih =>
    refine .cons ?_ ih
    exact .ordinary (by simp [Machine.advance,fetch,pure,Except.pure])
  | op fetch ran _ same _ ih =>
    refine .cons ?_ ih
    have next := Marked.stepOp (p := g) (stack := ks) fetch ran
    rw [same] at next
    exact .ordinary next

theorem follow (path : Approach policy q m dst t pc s) (div : Diverges g policy oracle ⟨⟨q,pc,s⟩,ks,m,h⟩) :
    Diverges g policy oracle ⟨⟨q,dst,t⟩,ks,m,h⟩ := by
  induction path with
  | here => exact div
  | jump fetch _ ih => exact ih (div.ordinary (by simp [Machine.advance,fetch,pure,Except.pure]))
  | op fetch ran _ same _ ih =>
    apply ih
    have next := Marked.stepOp (p := g) (stack := ks) fetch ran
    rw [same] at next
    exact div.ordinary next

private theorem reply {a : Paths.Location σ} (fetch : a.proc.code[a.pc]? = some (.step (.call name ty args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (xs,parents)))
    (response : Response ctx name xs a.mem a.host bit raw n k body) (stack : List Machine.Continuation) :
    Advances g ctx.policy ctx.oracle (config a stack)
      (ViveProofs.Divergence.resume (saved a args parents y z) stack bit raw n k) := by
  cases response with
  | native found leaf ans => exact Advances.one (.foreign (.dispatch fetch prep found leaf ans))
  | worker found local_ run =>
    have tail := Segment.resumed run.history.execution (saved a args parents y z) stack
    refine ⟨_,?_,tail⟩
    exact .ordinary (Marked.stepCall fetch prep found local_)

theorem advance (step : Paths.Action ctx a label b) (ks : List Machine.Continuation) :
    ∃ ls, Advances g ctx.policy ctx.oracle (config a ks) (config b ls) := by
  cases step with
  | op fetch ran _ => exact ⟨ks,Advances.one (.ordinary (Marked.stepOp fetch ran))⟩
  | enter fetch prep target local_ => exact ⟨_,Advances.one (.ordinary (Marked.stepCall fetch prep target local_))⟩
  | reply fetch prep response => exact ⟨ks,reply fetch prep response ks⟩

theorem step (go : Paths.Step prog ctx a event b) (ks : List Machine.Continuation) :
    ∃ ls, Advances g ctx.policy ctx.oracle (config a ks) (config b ls) := by
  obtain ⟨_,_,_,silent,moved,_⟩ := go
  obtain ⟨ls,done⟩ := advance moved ks
  exact ⟨ls,(approach silent ks).before done⟩

end ViveProofs.Ownership.Divergence
