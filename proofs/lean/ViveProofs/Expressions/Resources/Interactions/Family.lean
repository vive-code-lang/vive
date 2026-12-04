-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Interactions.Prefixes

/-! Expand an infinite lexical run into Reference transitions with
    precisely the same consumed receipts. For each receipt, a
    finite source prefix reaches its corresponding provider index.
    Transfer that prefix to rule out a shorter divergent replay. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Interactions
open Reference Lexical.Owned.Exact
open ViveProofs.Expressions.History (Journal Span Tracked CompleteAt replay cut)
open ViveProofs.Ownership.Divergence (Busy Possible)

open History.Physical (Keeps)
open ViveProofs.Ownership.Divergence (config saved approach family_iff)
variable {p : Body} {ctx : Session g σ} {t : Journal σ}

private theorem pendingAt {a : Paths.Location (σ × Nat)} (fetch : a.proc.code[a.pc]? = some (.step (.call name ty args ws) y z))
    (prep : prepareCall a.slots args ws = .ok (some (xs,parents)))
    (runs : Pending g policy o t name xs a.mem a.host) (ks : List Machine.Continuation) :
    Keeps g policy o t (config a ks) := by
  obtain ⟨q,found,local_,inf⟩ := runs
  have tail := inf.under (saved a args parents y z) ks
  apply Keeps.prior _ tail
  refine .cons ?_ .nil
  exact .ordinary (Marked.stepCall fetch prep found local_)

private theorem waiting (family : Family p g) (active : Paths.Active p (session ctx t) a)
    (outside : Paths.Outside p (Pending g ctx.policy ctx.oracle t) (a.expose p)) (stack : List Machine.Continuation) :
    Keeps g ctx.policy ctx.oracle t (config a stack) := by
  obtain ⟨_,_,req,_,run⟩ := outside
  obtain ⟨pc,slots,path,bound⟩ := (active.next_iff family).mp req
  cases bound with
  | call fetch prep _ =>
    exact (pendingAt (a := a.advance pc slots) fetch prep run stack).prior (approach path stack)

theorem follows (family : Family p g) (active : Paths.Active p (session ctx t) a)
    (run : Follows p g ctx.policy ctx.oracle t (a.expose p)) (ks : List Machine.Continuation) :
    Keeps g ctx.policy ctx.oracle t (config a ks) := by
  rcases run with stream|⟨es,focus,path,stop⟩
  · apply History.Physical.complete_at.mpr
    refine ⟨ViveProofs.Ownership.Divergence.forward family active (.inl stream.infinite) ks,?_⟩
    intro i ge has inf
    obtain ⟨_,_,moves,hit⟩ := reaches stream has
    obtain ⟨_,stack,rfl,_,segment⟩ := arrive family active ks moves
    exact Nat.not_lt.mpr (History.Physical.barrier segment ge inf) hit
  · obtain ⟨_,stack,rfl,live,segment⟩ := arrive family active ks path
    rcases stop with search|pending_
    · obtain ⟨_,found⟩ := live.progress family
      exact (Paths.not_searching found search.1).elim
    · exact (waiting family live pending_ stack).prior segment

def root (ctx : Session g σ) := Paths.Focus.start ctx.root ctx.args ctx.mem (ctx.host,0)
def initial (ctx : Session g σ) : ViveProofs.Divergence.Configuration σ :=
  ⟨Machine.frame ctx.proc ctx.args,[],ctx.mem,ctx.host⟩

theorem family (f : Family p g) (ctx : Session g σ) (defined : (p.definition ctx.root).isSome) :
    Follows p g ctx.policy ctx.oracle t (root ctx) ↔ History.Physical.history g ctx.policy ctx.oracle (initial ctx) t := by
  constructor
  · intro paths
    apply History.Physical.traced.mpr
    exact follows (ctx := ctx) f (Paths.initial f defined) paths []
  · intro run
    apply realize
    have seq := History.Physical.traced.mp run
    apply (CompleteAt.transfer (fun u => family_iff f (session ctx u) defined)).mpr
    exact seq.complete

end Interactions

end ViveProofs.Expressions.Resources
