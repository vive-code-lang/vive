-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Append.Model
import Vive.Core.Reference.Library.Call

/-! The selected append worker reserves for the donor’s exact
    length before opening a consuming cursor at its beginning. -/
namespace Vive.Core.Reference.Library.Collection

namespace Dense

namespace Append
def code (reserve move : String) : List Instr :=
  [.step (.len 3 1) 1 1,
   .step (.cmp .eq (.reg 3) (.lit 0)) 5 2,
   .step (.call reserve [] [0,3] []) 3 6,
   .step (.compactOpen 2 1 (.lit 0)) 4 4,
   .step (.call move [] [2,0,1] []) 5 5,
   .ret true,.ret false]
structure Kernel (p : Checked) (q : CheckedProc) where
  prepare : Worker p (Adapter.Implementation reserve p)
  move : Worker p (fun k => PLift (Move.Body_ k))
  body : Body q (code prepare.name move.name) 2
def inspect? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Kernel p q) := do
  let prepare ← Worker.find? p q 2 (reserve? p)
  let move ← Worker.find? p q 4 (fun k => body? k Move.code 1)
  let body ← body? q (code prepare.name move.name) 2
  return ⟨prepare,move,body.down⟩

private def initial (r : Request) := #[owned r.dst,owned r.src,none,none]
private def count (r : Request) := word r.src.len.toUInt64
private def loaded (r : Request) (d : Buffer) := #[owned d,owned r.src,none,count r]
private def cursor_ (r : Request) := Move.cursor r.empty 0 r.src.items.toList
private def opened (r : Request) := #[owned r.resized,none,some (cursor_ r),count r]
private def finished (r : Request) := #[owned r.merged,owned r.empty,none,count r]
private def ask_ (r : Request) (d : Buffer) := #[owned d,count r]
variable (g : Kernel p q) (r : Request)
private theorem begin_ (r : Request) : runOp pol (loaded r r.resized) m (.compactOpen 2 1 (.lit 0))=
    .ok ⟨true,opened r,m⟩ := by
  have h : readBuffer (loaded r r.resized) 1=.ok (r.src.cap,r.src.items) := rfl
  have z : readArg (loaded r r.resized) (.lit 0)=.ok 0 := rfl
  simp only [runOp,h,z,UInt64.toNat_zero,bind,Except.bind,pure,Except.pure,Nat.not_lt_zero,↓reduceIte]
  rfl
include g in
private theorem full (yes : r.allocation.ok) :
    Returns p r.policy (2*r.src.len+6) ⟨q,3,loaded r r.resized⟩ r.allocation.mem true
      (fields r.merged r.empty) r.allocation.mem := by
  let m := r.allocation.mem
  have ran := Move.moved (p:=p) (pol:=r.policy) (m:=m) (h:=0) (src:=r.empty) g.move.cert.down (space r yes)
  have last : Returns p r.policy 1 ⟨q,5,finished r⟩ m true (fields r.merged r.empty) m :=
    ⟨finished r,ret (g.body.site 5),rfl⟩
  have worker := g.move.call (s:=opened r) (g.body.site 4) rfl ran (Nat.le_refl 3) rfl last
  exact worker.before (step (g.body.site 3) (begin_ r))

include g in
private theorem done (h : r.src.len≠0) :
    Returns p r.policy (2*r.src.len+6) ⟨q,if r.allocation.ok then 3 else 6,loaded r r.resized⟩
      r.allocation.mem r.result.ok (fields r.result.dst r.result.src) r.result.mem := by
  cases e : r.allocation.ok
  · simp only [Request.result,h,e,Bool.false_eq_true,↓reduceIte,refused r e]
    exact ⟨_,ret (g.body.site 6),rfl⟩
  · simp only [Request.result,h,e,↓reduceIte]
    exact full g r e

def Kernel.reserveCost (g : Kernel p q) := g.prepare.cert.cost.bound 0
include g in
private theorem prepared (h : r.src.len ≠ 0) :
    Returns p r.policy (g.reserveCost+1+(2*r.src.len+6)) ⟨q,2,loaded r r.dst⟩
      r.mem r.result.ok (fields r.result.dst r.result.src) r.result.mem := by
  have ran : Returns p r.policy g.reserveCost (Machine.frame g.prepare.proc (ask_ r r.dst)) r.mem
      r.allocation.ok (ask_ r r.resized) r.allocation.mem := g.prepare.cert.executes r.reserve
  exact g.prepare.call (g.body.site 2) rfl ran (Nat.le_refl 2) rfl (done g r h)

private theorem zero (r : Request) : runOp r.policy (loaded r r.dst) r.mem (.cmp .eq (.reg 3) (.lit 0)) =
    .ok ⟨decide (r.src.len=0),loaded r r.dst,r.mem⟩ := by
  have enc : (r.src.len.toUInt64 == 0)=decide (r.src.len=0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' (sized r.source),UInt64.toNat_zero]
  rw [←enc]; rfl
def Kernel.cost (g : Kernel p q) : Adapter.Cost := ⟨g.reserveCost+9,2⟩
theorem Kernel.runs (g : Kernel p q) (r : Request) : (spec r).runs p q (g.cost.bound r.src.len) := by
  change Returns _ _ _ (Machine.frame q (fields r.dst r.src)) r.mem r.result.ok (fields r.result.dst r.result.src) r.result.mem
  rw [Machine.frame,entry_vacant_locals g.body.vacant]
  have load : runOp r.policy (initial r) r.mem (.len 3 1)=.ok ⟨true,loaded r r.dst,r.mem⟩ := rfl
  let n := g.reserveCost+1+(2*r.src.len+6)
  have next : run p r.policy q r.mem (n+2) 0 (initial r)=
      run p r.policy q r.mem n (if decide (r.src.len=0) then 5 else 2) (loaded r r.dst) :=
    (step (g.body.site 0) load).trans (step (g.body.site 1) (zero r))
  have eq : g.cost.bound r.src.len = n+2 := by unfold Kernel.cost Adapter.Cost.bound n; dsimp only; omega
  rw [eq]
  by_cases nil_ : r.src.len=0
  · rw [decide_eq_true nil_] at next
    simp only [Request.result,nil_,↓reduceIte]
    refine ⟨loaded r r.dst,next.trans ?_,rfl⟩
    exact ret (g.body.site 5)
  rw [decide_eq_false nil_] at next
  exact (prepared g r nil_).before next
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) :=
  (inspect? p q).map (fun g => ⟨g.cost,g.runs⟩)
end Append
end Dense

end Vive.Core.Reference.Library.Collection
