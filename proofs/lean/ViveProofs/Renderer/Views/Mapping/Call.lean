-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Exchange
import ViveProofs.Renderer.Views.Mapping.Kernel

/-! The residual invocation enters the resolved function, follows
    its checked finite path and restores addressed arguments to its
    caller on either return edge. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open ByteCopy (Locals board)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable (c : Check find w p) (a : Inputs w s p j) (t : Locals)
variable {m : Heap} {x : UInt64}

def branch (p : Plan) (r : Route) (v : Reply) :=
  if v.ok then r.label (p.call+1) else p.binding.site.no

def arrived (c : Check find w p) (s : Slots) (ks : List Saved) (t : Locals) (m : Heap) (v : Reply) :=
  point w s ks (branch p c.route v) (receive t v) m

private def passArgs (c : Check find w p) (j : Job) :=
  routes w.params.length c.method.first c.method.second j.cap.isSome

private def saved (c : Check find w p) (s : Slots) (j : Job) (t : Locals) : Saved :=
  ⟨w,board w s (prepare t j.cap),passArgs c j,c.route.spec.site⟩

private theorem resolved : find c.route.spec.site.symbol = some c.method.kernel.callee := by
  rw [c.callee.2.1]
  exact c.method.found

include a in
private theorem enter_ (h : t.sample = atom x) :
    advance find w ⟨c.route.label p.call,board w s (prepare t j.cap),m⟩ ks =
      .go c.method.kernel.worker (C.Views.initial c.method.kernel.worker (arguments x j.cap) m) (saved c s j t::ks) := by
  have present := accesses a
  have pass : c.route.spec.site.routes w.vars c.method.kernel.callee.worker.params = some (passArgs c j) := by
    rw [c.callee.2.1]
    change p.binding.site.routes _ _ = _
    unfold passArgs
    rw [←present]
    exact c.method.passed
  have room : j.cap.isSome → w.params.length+8 < s.size := by rw [←present]; exact a.roomCap
  have got : Call.gather w.vars (board w s (prepare t j.cap)) m (passArgs c j) = some (arguments x j.cap) := send a.room room h
  simp [advance,ordinary,c.callee.1,Program.enter,Call.Site.rejected,c.callee.2.2,resolved c,pass,got,
    select,c.method.kernel.plain,saved,Kernel.worker]

private theorem returned_ (h : t.sample = atom x) :
    returning (c.method.kernel.invoke x j.cap).result m (saved c s j t::ks) =
      (c.method.apply x j.cap).result.elim .undefined (arrived c s ks t m) := by
  cases res : (c.method.kernel.invoke x j.cap).result with
  | none => simp [Method.apply,res,returning]
  | some r =>
    obtain ⟨ok,child⟩ := r
    have up := restore (lhs:=c.method.first) (rhs:=c.method.second) (s:=s) (n:=w.params.length) h res
    unfold Method.apply
    simp only [res,Option.map_some,Option.elim_some,returning,leave,saved,passArgs,board,up]
    simp [arrived,point,board,branch,exchange,C.Scalar.Invocation.exit,c.callee.2.1]

include a in
theorem apply_ (h : t.sample = atom x) :
    Passage find Packed.portable ((c.method.apply x j.cap).steps+1)
      (point w s ks (c.route.label p.call) (prepare t j.cap) m)
      ((c.method.apply x j.cap).result.elim .undefined (arrived c s ks t m)) := by
  refine .step (by intro site hit; cases Block.call.inj (Option.some.inj (c.callee.1.symm.trans hit)); simp [resolved c]) ?_
  rw [enter_ c a t h,←returned_ c t h]
  exact invoked c.method.kernel

include a in
theorem present {v : Reply} (got : (c.method.apply x j.cap).result = some v) : Access p v.captured := by
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some'.mp got
  simpa [Access,exchange] using accesses a

theorem byValue (v : Reply) (got : (c.method.apply x j.cap).result = some v) (plain : c.method.first=false) : v.value = x := by
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some'.mp got
  simp [exchange,returned,plain]

end ViveProofs.Renderer.Views.Mapping
