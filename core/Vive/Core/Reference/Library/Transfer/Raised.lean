-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Transfer.Exchange
import Vive.Core.Reference.Library.Transfer.Borrowed

/-! The actual prelude reaches the bound native request.
    A fault at that site enters no ordinary continuation.
    In a borrowed frame, caller destruction preserves the
    memory supplied by the faulting callback. -/
namespace Vive.Core.Reference.Library.Transfer

open Provider.Synchronous (Service Raised disposed)
open Provider.Replay (Request)
open Adapter (site Binding World)
variable {e : World I W V} {s : Service σ}

theorem raised_before (a : Machine.Span p policy steps (.next f ks m) (.next g ps n))
    (r : Raised s p policy g ps n h stop mem k) : Raised s p policy f ks m h stop mem k := by
  induction steps generalizing f ks m with
  | zero => cases a; exact r
  | succ _ ih =>
    obtain ⟨_,_,_,edge,rest⟩ := a.uncons
    exact .before (.ordinary edge) (ih rest)

def Call.issued (a : Call e p q point symbol ins) (x : I) : Request p (site e q a.pc a.pre.out x) where
  name := a.name
  types := a.types
  positions := a.positions
  windows := []
  yes := a.yes
  no := a.no
  values := (e x).slots ins
  parents := []
  callee := a.callee
  leaf := .external symbol
  site := a.here
  prepared := by
    have h := (Binding.whole e a.pre.out a.positions).prepare x
    simpa [Binding.whole,a.args,site] using h
  found := a.found
  native := a.native

theorem Exchange.raised (t : Exchange e p q symbol args ins replies tag result)
    (sent : s t.visit.call.callee.decl ((e x).slots ins) ((e x).memory 0) h = .ok (.fault why,n,k))
    (kept : Borrowed ((e x).slots t.visit.call.pre.out)) :
    Raised s p (e x).policy (Machine.frame q ((e x).slots args)) [] ((e x).memory 0) h (.fault why) n k := by
  let req := t.visit.call.issued x
  have dispose_ : disposed req [] n = n := Borrowed.disposed kept
  have crash : Raised s p (e x).policy (site e q t.visit.call.pc t.visit.call.pre.out x) [] ((e x).memory 0)
      h (.fault why) (disposed req [] n) k := .here req sent
  rw [dispose_] at crash
  obtain ⟨_,_,pre⟩ := t.visit.call.pre.path.span x []
  rw [t.visit.memory_] at pre
  have before := raised_before pre crash
  have eq : (Point.first q args).at q (e x) = Machine.frame q ((e x).slots args) := by
    simp [Point.first,Point.at,(e x).enter _ t.vacant,Machine.frame]
  rw [←eq]
  exact before

end Vive.Core.Reference.Library.Transfer
