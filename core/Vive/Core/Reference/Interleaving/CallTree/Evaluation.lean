-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Receipts
import Vive.Core.Reference.Provider.Invocation
import Vive.Memory.Runtime

/-! An invocation tree extracted from a completed scheduled worker.
    Calls use the actual prepared inputs and returned slots. Nested
    forks interleave their children before resuming the parent. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame Continuation frame)
open Provider (Observed)
open Hosted (Driver)
open Vive.Memory (Interleave)

structure Observe (α : Type) where
  operation : Op → Slots → Memory → Effect → List α
  answer : Proc → Slots → Memory → Effect → List α

inductive Change (policy : RunPolicy) (d : Proc) (s : Slots) (m : Memory) (op : Op) : Effect → Prop where
  | value (step : runOp policy s m op = .ok out) : Change policy d s m op out
  | denied (can : Provider.canRefuse op) : Change policy d s m op ⟨false,s,m⟩
  | scheduled (step : Observed d op s ok slots) (kept : Hosted.Update op s m slots mem) :
    Change policy d s m op ⟨ok,slots,mem⟩

def next (f : Frame) (y n : Nat) (ok : Bool) (slots : Slots) : Frame :=
  ⟨f.proc,if ok then y else n,slots⟩

def resume (f : Frame) (args : List Nat) (parents : List (Nat × ByteView)) (y n : Nat) (ok : Bool) (slots : Slots) : Frame :=
  ParallelReturn.resumeCaller (Provider.save f args parents y n) ok slots

def merge (f : Frame) (fork : Parallel.Site) (l : Bool) (xs : Slots) (r : Bool) (ys : Slots) : Frame :=
  ⟨f.proc,fork.continuation l r,restoreArgs (restoreArgs f.slots fork.left.slots xs) fork.right.slots ys⟩

def save (f : Frame) (fork : Parallel.Site) :=
  {f with slots := moveArgs f.slots (fork.left.slots ++ fork.right.slots)}

/-- Local execution until a return. Memory and provider state are
    sampled at each operation, so a peer can have advanced in between.
    The global journal supplies the chronological state transitions. -/
inductive Eval (o : Observe α) (d : Driver σ) (p : Checked) (policy : RunPolicy) :
    Frame → List α → Bool → Slots → Prop where
  | ret {f : Frame} (site : f.proc.code[f.pc]? = some (.ret ok)) : Eval o d p policy f [] ok f.slots
  | jump {f : Frame} (site : f.proc.code[f.pc]? = some (.jump y)) (tail : Eval o d p policy {f with pc := y} xs ok slots) :
    Eval o d p policy f xs ok slots
  | op {f : Frame} (site : f.proc.code[f.pc]! = .step op y n)
      (act : Change policy f.proc.decl f.slots m op out)
      (tail : Eval o d p policy (next f y n out.ok out.slots) xs ok slots) :
    Eval o d p policy f (o.operation op f.slots m out ++ xs) ok slots
  | refused {f : Frame} (site : f.proc.code[f.pc]? = some (.step (.call name ts args ws) y n))
      (test : prepareCall f.slots args ws = .ok none) (tail : Eval o d p policy {f with pc := n} xs ok slots) :
    Eval o d p policy f xs ok slots
  | call {f : Frame} (site : f.proc.code[f.pc]? = some (.step (.call name ts args ws) y n))
      (prepared : prepareCall f.slots args ws = .ok (some (actual,parents)))
      (found : Machine.findProc p name = .ok callee) (plain : callee.decl.nativeLeaf.isNone)
      (body : Eval o d p policy (frame callee actual) xs tag returned)
      (tail : Eval o d p policy (resume f args parents y n tag returned) ys ok slots) :
    Eval o d p policy f (xs ++ ys) ok slots
  | foreign {f : Frame} (site : f.proc.code[f.pc]? = some (.step (.call name ts args ws) y n))
      (prepared : prepareCall f.slots args ws = .ok (some (actual,parents)))
      (found : Machine.findProc p name = .ok callee) (native : callee.decl.nativeLeaf = some leaf)
      (sent : d callee.decl actual m h = .ok (some out,k))
      (tail : Eval o d p policy (resume f args parents y n out.ok out.slots) xs ok slots) :
    Eval o d p policy f (o.answer callee.decl actual m out ++ xs) ok slots
  | fork {f : Frame} (site : Parallel.site f.proc f.pc = .ok fork)
      (lp : Machine.findProc p fork.left.name = .ok left) (rp : Machine.findProc p fork.right.name = .ok right)
      (first : Eval o d p policy (frame left (gather f.slots fork.left)) xs l a)
      (second : Eval o d p policy (frame right (gather f.slots fork.right)) ys r b)
      (order : Interleave xs ys log)
      (tail : Eval o d p policy (merge (save f fork) fork l a r b) zs ok slots) :
    Eval o d p policy f (log ++ zs) ok slots

end Vive.Core.Reference.Interleaving.CallTree
