-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Split.Model
import Vive.Core.Reference.Library.Call

/-! The selected split publishes an exact-sized suffix buffer and
    a prefix in the original allocation. Bounds rejection precedes
    allocation, and allocation refusal precedes transfer. -/
namespace Vive.Core.Reference.Library.Collection

namespace Dense

namespace Split
def code (worker : String) : List Instr :=
  [.step (.len 4 0) 1 1,
   .step (.cmp .le (.reg 1) (.reg 4)) 2 8,
   .step (.bin .sub 5 (.reg 4) (.reg 1)) 3 3,
   .step (.init 2 (.reg 5)) 4 8,
   .step (.compactOpen 3 0 (.reg 1)) 5 7,
   .step (.call worker [] [3,2,0] []) 6 6,
   .ret true,.step (.releaseEmpty 2) 8 7,.ret false]
structure Kernel (p : Checked) (q : CheckedProc) where
  move : Worker p (fun k => PLift (Move.Body_ k))
  body : Body q (code move.name) 3
def inspect? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Kernel p q) := do
  let move ← Worker.find? p q 5 (fun k => body? k Move.code 1)
  let body ← body? q (code move.name) 3
  return ⟨move,body.down⟩
private def frame_ (r : Request) (src dst cursor len n : Option Value) := #[src,word r.index,dst,cursor,len,n]
private def len (r : Request) := word r.src.len.toUInt64
private def amount (r : Request) := word r.units.toUInt64
private def initial (r : Request) := frame_ r (owned r.src) none none none none
private def loaded (r : Request) := frame_ r (owned r.src) none none (len r) none
private def prepared (r : Request) (ok : Bool) :=
  frame_ r (owned r.src) (if ok then owned r.fresh else none) none (len r) (amount r)
private def opened (r : Request) := frame_ r none (owned r.fresh) (some (Move.cursor r.front 0 r.tail)) (len r) (amount r)
private def finished (r : Request) := frame_ r (owned r.front) (owned r.back) none (len r) (amount r)
variable (g : Kernel p q) (r : Request)
private theorem begin_ (fit : r.inside) :
    runOp pol (prepared r true) m (.compactOpen 3 0 (.reg 1))=.ok ⟨true,opened r,m⟩ := by
  have h : readBuffer (prepared r true) 0=.ok (r.src.cap,r.src.items) := rfl
  have i : readArg (prepared r true) (.reg 1)=.ok r.index := rfl
  have ready : ¬r.src.items.size < r.index.toNat := Nat.not_lt.mpr fit
  simp only [runOp,h,i,bind,Except.bind,pure,Except.pure,if_neg ready]; rfl
include g in
private theorem staged (fit : r.inside) :
    Returns p r.policy (2*r.units+6) ⟨q,4,prepared r true⟩ m true (fields r true) m := by
  have spare : r.fresh.len+r.tail.length ≤ r.fresh.cap := by simp [Request.fresh,Capacity.State.len]
  have ran := Move.moved (p:=p) (pol:=r.policy) (m:=m) (h:=0) (src:=r.front) g.move.cert.down spare
  rw [count] at ran
  have last : Returns p r.policy 1 ⟨q,6,finished r⟩ m true (fields r true) m :=
    ⟨finished r,ret (g.body.site 6),rfl⟩
  have worker := g.move.call (s:=opened r) (g.body.site 5) rfl ran (Nat.le_refl 3) rfl last
  exact worker.before (step (g.body.site 4) (begin_ r fit))
private theorem issue : runOp r.policy (prepared r false) r.mem (.init 2 (.reg 5))=
    .ok ⟨r.acquire.1,prepared r r.acquire.1,r.acquire.2⟩ := by
  have i : readArg (prepared r false) (.reg 5)=.ok r.units.toUInt64 := rfl
  simp only [runOp,i,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' (bound r),Request.acquire]
  cases Reference.request r.policy r.mem r.units with
  | mk b m => cases b <;> rfl
private theorem sub (fit : r.inside) :
    runOp r.policy (loaded r) r.mem (.bin .sub 5 (.reg 4) (.reg 1))=.ok ⟨true,prepared r false,r.mem⟩ := by
  have eq : r.units.toUInt64=r.src.len.toUInt64-r.index := by simpa [Request.units] using UInt64.ofNat_sub fit
  unfold prepared amount; rw [eq]; rfl
include g in
private theorem allocate (fit : r.inside) :
    Returns p r.policy (2*r.units+8) ⟨q,2,loaded r⟩ r.mem r.ok (fields r r.ok) r.after := by
  let n := 2*r.units+6
  have steps : run p r.policy q r.mem (n+2) 2 (loaded r)=
      run p r.policy q r.acquire.2 n (if r.acquire.1 then 4 else 8) (prepared r r.acquire.1) :=
    (step (g.body.site 2) (sub r fit)).trans (step (g.body.site 3) (issue r))
  simp only [Request.ok,Request.after,fit,decide_true,Bool.true_and,↓reduceIte]
  cases e : r.acquire.1
  · rw [e] at steps
    exact ⟨prepared r false,steps.trans (ret (g.body.site 8)),rfl⟩
  · rw [e] at steps
    exact (staged g r fit).before steps
private theorem inside :
    runOp r.policy (loaded r) r.mem (.cmp .le (.reg 1) (.reg 4))=.ok ⟨decide r.inside,loaded r,r.mem⟩ := by
  have cmp : IR.Cmp.le.eval r.index r.src.len.toUInt64=decide r.inside := by simpa [Request.inside] using cmp_le r.index.toNat_lt (sized r.valid)
  rw [←cmp]; rfl
theorem Kernel.runs (g : Kernel p q) (r : Request) : (spec r).runs p q (10+2*r.units) := by
  change Returns _ _ _ (Machine.frame q (fields r false)) r.mem r.ok (fields r r.ok) r.after
  rw [Machine.frame,entry_vacant_locals g.body.vacant,Nat.add_comm 10]
  have load : runOp r.policy (initial r) r.mem (.len 4 0)=.ok ⟨true,loaded r,r.mem⟩ := rfl
  let n := 2*r.units+8
  have next : run p r.policy q r.mem (n+2) 0 (initial r)=
      run p r.policy q r.mem n (if decide r.inside then 2 else 8) (loaded r) :=
    (step (g.body.site 0) load).trans (step (g.body.site 1) (inside r))
  by_cases h : r.inside
  · rw [decide_eq_true h] at next
    exact (allocate g r h).before next
  rw [decide_eq_false h] at next
  simp only [Request.ok,Request.after,h,decide_false,Bool.false_and,↓reduceIte]
  exact ⟨loaded r,next.trans (ret (g.body.site 8)),rfl⟩
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) :=
  (inspect? p q).map (fun g => ⟨⟨10,2⟩,g.runs⟩)
end Split
end Dense

end Vive.Core.Reference.Library.Collection
