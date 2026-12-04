-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDrain.Model
import Vive.Core.Reference.Library.VectorInto.Recover

/-! The checked count worker controls whether finish restores the drain
or calls the recovery worker. Only a zero count reaches recovery. -/
namespace Vive.Core.Reference.Library.VectorDrain
open Machine
open VectorInto (Cursor Sized Request iterator)

def finishCode (count recover : String) : List Instr :=
  [.step (.unpack 0 [3]) 1 1,.step (.call count [] [3,2] []) 2 5,.step (.cmp .eq (.reg 2) (.lit 0)) 3 5,
   .step (.call recover [] [3,1] []) 4 4,.ret true,.step (.pack 0 [3]) 6 6,.ret false]

structure Finishes (p : Checked) (q : CheckedProc) where
  count : Worker p (fun t => PLift (VectorInto.Query.length.Certificate t))
  recover : Worker p (VectorInto.Recovery p)
  body : Body q (finishCode count.name recover.name) 2

def Finishes.read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Finishes p q) := do
  let count ← Worker.find? p q 1 (fun t => body? t VectorInto.Query.length.code 1)
  let recover ← Worker.find? p q 3 (VectorInto.Recovery.read? p)
  let body ← body? q (finishCode count.name recover.name) 2
  return ⟨count,recover,body.down⟩

private def queued (r : Request) (n : Option Value := none) : Slots := #[some (drain r.cap r.value),none,n,none]
private def staged (r : Request) (n : Option Value := none) : Slots := #[none,none,n,some (iterator r.cap r.value)]
private def countOf (r : Request) := word r.value.pending.size.toUInt64
private def done_ (r : Request) : Slots := #[none,some (.buffer r.cap r.value.kept),countOf r,none]

private theorem measured (h : Finishes p q) (r : Request)
    (tail : Returns p r.policy n ⟨q,2,staged r (countOf r)⟩ r.mem yes out r.mem) :
    Returns p r.policy (4+1+n+1) (frame q (pair r.cap r.value)) r.mem yes out r.mem := by
  let args := VectorInto.pair r.cap r.value none
  let data := VectorInto.pair r.cap r.value (countOf r)
  have work : Returns p r.policy 4 (frame h.count.proc args) r.mem true data r.mem :=
    VectorInto.Query.Certificate.executes h.count.cert.down r
  have pass : ([3,2].map fun i => (staged r)[i]!).toArray = args := rfl
  have restored : restoreArgs (moveArgs (staged r) [3,2]) [3,2] data = staged r (countOf r) := rfl
  have site : q.code[1]? = some (.step (.call h.count.name [] [3,2] []) 2 5) := h.body.site 1
  have call := h.count.call site pass work (by change 2 ≤ 2; decide) restored tail
  have open_ : runOp r.policy (queued r) r.mem (.unpack 0 [3]) = .ok ⟨true,staged r,r.mem⟩ := rfl
  rw [frame,entry_vacant_locals h.body.vacant]
  exact call.before (step (h.body.site 0) open_)

private theorem check (r : Request) (fits : r.value.pending.size < 2^64) :
    runOp r.policy (staged r (countOf r)) r.mem (.cmp .eq (.reg 2) (.lit 0)) =
      .ok ⟨r.value.pending.size == 0,staged r (countOf r),r.mem⟩ := by
  have eq : (r.value.pending.size.toUInt64 == 0) = (r.value.pending.size == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,← UInt64.toNat_inj,UInt64.reduceToNat,UInt64.toNat_ofNat_of_lt' fits]
  rw [← eq]
  rfl

private theorem returnsVector (h : Finishes p q) (r : Request) (empty : r.value.pending.size = 0) :
    Returns p r.policy 7 ⟨q,3,staged r (countOf r)⟩ r.mem true (restored r.cap r.value.kept) r.mem := by
  have stop : r.value.unread = [] := List.length_eq_zero_iff.mp (by simpa using empty)
  have same : r.value.finish = r.value.kept := by simp [Core.Compaction.finish,Core.Compaction.contents,stop]
  have callee := h.recover.cert.counted r
  simp only [Core.Compaction.Finish.cost,empty,or_true,↓reduceIte,Adapter.Call.runs,VectorInto.remaining,same] at callee
  let s := staged r (countOf r)
  have pass : ([3,1].map fun i => s[i]!).toArray = VectorInto.pair r.cap r.value none := rfl
  have ready : restoreArgs (moveArgs s [3,1]) [3,1] (restored r.cap r.value.kept) = done_ r := rfl
  have site : q.code[3]? = some (.step (.call h.recover.name [] [3,1] []) 4 4) := h.body.site 3
  have tail : Returns p r.policy 1 ⟨q,4,done_ r⟩ r.mem true (restored r.cap r.value.kept) r.mem :=
    ⟨_,ret (h.body.site 4),rfl⟩
  exact h.recover.call site pass callee (by change 2 ≤ 2; decide) ready tail

private theorem refuse (h : Finishes p q) (r : Request) :
    Returns p r.policy 2 ⟨q,5,staged r (countOf r)⟩ r.mem false (pair r.cap r.value) r.mem := by
  let n := countOf r
  have save : runOp r.policy (staged r n) r.mem (.pack 0 [3]) = .ok ⟨true,queued r n,r.mem⟩ := rfl
  exact ⟨_,(step (h.body.site 5) save).trans (ret (h.body.site 6)),rfl⟩

def finishSteps (r : Sized) := if r.val.value.pending.size = 0 then 14 else 9

theorem Finishes.counted (h : Finishes p q) (x : Sized) : (finish x).runs p q (finishSteps x) := by
  let r := x.val
  let empty := r.value.pending.size == 0
  let n := if empty then 7 else 2
  have end_ : Returns p r.policy n ⟨q,if empty then 3 else 5,staged r (countOf r)⟩ r.mem empty
      (if empty then restored r.cap r.value.kept else pair r.cap r.value) r.mem := by
    unfold n
    cases e : empty
    · exact refuse h r
    · exact returnsVector h r (beq_iff_eq.mp e)
  have branch : Returns p r.policy (n+1) ⟨q,2,staged r (countOf r)⟩ r.mem empty
      (if empty then restored r.cap r.value.kept else pair r.cap r.value) r.mem :=
    end_.before (step (h.body.site 2) (check r x.property))
  have cost : finishSteps x = 4+1+(n+1)+1 := by simp only [finishSteps,n,empty,beq_iff_eq,r]; split <;> rfl
  rw [cost]
  exact measured h r branch

theorem Finishes.executes (h : Finishes p q) (x : Sized) : (finish x).runs p q 14 := by
  exact (h.counted x).extend (by unfold finishSteps; split <;> omega)

theorem Finishes.empty (h : Finishes p q) (r : Request) (noItems : r.value.pending.size = 0) :
    Returns p r.policy 14 (frame q (pair r.cap r.value)) r.mem true (restored r.cap r.value.kept) r.mem := by
  have done_ := h.executes ⟨r,by rw [noItems]; decide⟩
  simpa only [finish,Adapter.Call.runs,noItems,beq_self_eq_true,↓reduceIte] using done_

def finish? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation finish p q) := do
  let h ← Finishes.read? p q
  return ⟨⟨14,0⟩,h.executes⟩

end Vive.Core.Reference.Library.VectorDrain
