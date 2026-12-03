-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Session
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Language
import Vive.Compiler.Correspondence.Marked.Segment

/-! The current invocation has its own sequence of completed replies.
It occupies a frame on a typed prefix of the whole execution. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Machine
open Marked (Exchange Segment History)
variable {g : Checked} {ctx : Session g σ}

structure Running (ctx : Session g σ) (q : CheckedProc) (args : Slots) (pc : Nat) (s : Slots)
    (m : Memory) (h : σ) (prior : List Exchange) : Prop where
  arity : args.size = q.decl.args.length
  segment : ∃ n k, Segment g ctx.policy ctx.oracle q args n k pc s m h prior
  reached : ctx.Reached q pc s m h

namespace Running

theorem root (ctx : Session g σ) : Running ctx ctx.proc ctx.args 0 (entrySlots ctx.proc ctx.args) ctx.mem ctx.host [] :=
  ⟨ctx.inputs.arity,⟨_,_,.start⟩,ctx.begin⟩

theorem jump (past : Running ctx q args pc s m h prior) (fetch : q.code[pc]? = some (.jump dst)) :
    Running ctx q args dst s m h prior := by
  obtain ⟨count,⟨_,_,seg⟩,ks,seen⟩ := past
  exact ⟨count,⟨_,_,seg.jump fetch⟩,ks,seen.next (.ordinary (by simp [advance,fetch,pure,Except.pure]))⟩

theorem step (past : Running ctx q args pc s m h prior) (fetch : q.code[pc]? = some (.step op y z))
    (ran : runOp ctx.policy s m op = .ok out) :
    Running ctx q args (if out.ok then y else z) out.slots out.mem h (prior ++ Marked.effects q op s out) := by
  obtain ⟨count,⟨_,_,seg⟩,ks,seen⟩ := past
  exact ⟨count,⟨_,_,seg.op fetch ran⟩,ks,seen.next (.ordinary (Marked.stepOp fetch ran))⟩

theorem child (past : Running ctx q args pc s m h prior) (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (actual,parents))) (found : findProc g name = .ok target)
    (local_ : target.decl.nativeLeaf.isSome = false) : Running ctx target actual 0 (entrySlots target actual) m h [] := by
  have typed := past.reached.arguments fetch prep found
  obtain ⟨_,seen⟩ := past.reached
  exact ⟨typed.arity,⟨_,_,.start⟩,_,seen.next (.ordinary (Marked.stepCall fetch prep found local_))⟩

theorem call (past : Running ctx q args pc s m h prior) (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (actual,parents))) (found : findProc g name = .ok target)
    (local_ : target.decl.nativeLeaf.isSome = false)
    (run : Marked.History g ctx.policy ctx.oracle target 0 (entrySlots target actual) m h events ok out n k) :
    Running ctx q args (if ok then y else z) (restoreArgs (moveArgs s xs) xs (restoreParents parents out)) n k
      (prior ++ [answer name actual ok out]) := by
  obtain ⟨count,⟨_,_,seg⟩,ks,seen⟩ := past
  exact ⟨count,⟨_,_,seg.call fetch prep found local_ run⟩,ks,
    resumed run (seen.next (.ordinary (Marked.stepCall fetch prep found local_)))⟩

theorem native (past : Running ctx q args pc s m h prior) (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok (some (actual,parents))) (found : findProc g name = .ok target)
    (leaf : target.decl.nativeLeaf = some provider) (reply : ctx.oracle provider actual m h out k) :
    Running ctx q args (if out.ok then y else z) (restoreArgs (moveArgs s xs) xs (restoreParents parents out.slots)) out.mem k
      (prior ++ [answer name actual out.ok out.slots]) := by
  obtain ⟨count,⟨_,_,seg⟩,ks,seen⟩ := past
  exact ⟨count,⟨_,_,seg.native fetch prep found leaf reply⟩,ks,
    seen.next (.foreign (.dispatch fetch prep found leaf reply))⟩

theorem allows (past : Running ctx q args pc s m h prior) (valid : Marked.Validation q plan (some g))
    (now : Marked.Observes g ctx.policy ctx.oracle q pc s m h [] point m h) :
    Marked.Allows ⟨entrySlots q args,prior⟩ point plan prior := by
  obtain ⟨_,_,seg⟩ := past.segment
  simpa using valid.allows past.arity (seg.follow now) (.inr rfl)

end Running
end Vive.Compiler.Correspondence.Lexical.Owned.Exact
