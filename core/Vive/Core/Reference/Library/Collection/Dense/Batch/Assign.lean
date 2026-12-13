-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Batch.Model
import Vive.Core.Reference.Library.Compaction.Clear

/-! Equal lengths select an in-place overwrite. Otherwise the clear
    worker is called only after an exact capacity request succeeds. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Batch
open Machine Library.Compaction
namespace Request
variable (r : Request)
def ticket := Reference.request r.policy r.mem (r.n-r.cap)
def dest := max r.n r.cap
def assign : Adapter.Call :=
  if r.n = r.items.size then r.call true r.cap r.copied r.mem
  else if r.ticket.1 then r.call true r.dest r.copied (Truncate.discard r.ticket.2 r.items.toList) r.items.size
  else r.call false r.cap r.items r.ticket.2
end Request

private def code (clear : String) : List Instr :=
  [.step (.len 2 1) 1 1,.step (.len 3 0) 2 2,.step (.cmp .eq (.reg 2) (.reg 3)) 3 5,
   .step (.copyFromSlice 0 (.lit 0) (.reg 2) 1) 4 9,.ret true,.step (.reserve 0 (.reg 2)) 6 9,
   .step (.call clear [] [0] []) 7 9,.step (.appendSlice 0 1) 8 9,.ret true,.ret false]

structure Assigns (p : Checked) (q : CheckedProc) where
  clear : Worker p (Adapter.Implementation Truncate.clear p)
  body : Body q (code clear.name) 2

private def state (r : Request) (cap : Nat) (xs : Array Value) :=
  ((r.args cap xs).push (word r.n.toUInt64)).push (word r.items.size.toUInt64)
private abbrev first (r : Request) := state r r.cap r.items

private theorem Assigns.start (h : Assigns p q) (r : Request) :
    run p r.policy q r.mem (fuel+3) 0 (entrySlots q (r.args r.cap r.items)) =
      run p r.policy q r.mem fuel (if r.n = r.items.size then 3 else 5) (first r) := by
  let s := ((r.args r.cap r.items).push none).push none
  let t := s.set! 2 (word r.n.toUInt64)
  have n : runOp r.policy s r.mem (.len 2 1) = .ok ⟨true,t,r.mem⟩ := rfl
  have old : runOp r.policy t r.mem (.len 3 0) = .ok ⟨true,first r,r.mem⟩ := rfl
  have test : runOp r.policy (first r) r.mem (.cmp .eq (.reg 2) (.reg 3)) =
      .ok ⟨decide (r.n = r.items.size),first r,r.mem⟩ := by
    have same : (r.n.toUInt64 == r.items.size.toUInt64) = decide (r.n = r.items.size) := by
      apply Bool.eq_iff_iff.mpr
      simp [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' r.fits,
        UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt r.valid r.fit)]
    rw [←same];rfl
  rw [entry_vacant_locals h.body.vacant]
  change run _ _ _ _ _ _ s = _
  rw [step (h.body.site 0) n,if_pos rfl,step (h.body.site 1) old,if_pos rfl,step (h.body.site 2) test]
  simp

private theorem overwrite (r : Request) (same : r.n = r.items.size) :
    runOp r.policy (first r) r.mem (.copyFromSlice 0 (.lit 0) (.reg 2) 1) =
      .ok ⟨true,state r r.cap r.copied,r.mem⟩ := by
  have view : liveAt (first r) 1 = .ok (Store.slice r.data) := rfl
  have root : liveAt (first r) 0 = .ok (.buffer r.cap r.items) := rfl
  have n : readArg (first r) (.reg 2) = .ok r.n.toUInt64 := rfl
  have width : r.n.toUInt64.toNat = r.n := UInt64.toNat_ofNat_of_lt' r.fits
  have empty (k) := Array.extract_empty_of_stop_le_start (xs:=r.items) (Nat.le_refl k)
  rw [r.overwrite view root (show readArg (first r) (.lit 0)=.ok 0 from rfl) n
    (by simp [width]) (Nat.le_of_eq (width.trans same)),width,same]
  simp [empty]
  rfl

private theorem reserve (r : Request) (receipt : r.ticket=(ok,m)) :
    runOp r.policy (first r) r.mem (.reserve 0 (.reg 2)) =
      .ok ⟨ok,if ok then state r r.dest r.items else first r,m⟩ := by
  have root : liveAt (first r) 0 = .ok (.buffer r.cap r.items) := rfl
  have n : readArg (first r) (.reg 2) = .ok r.n.toUInt64 := rfl
  have width : r.n.toUInt64.toNat = r.n := UInt64.toNat_ofNat_of_lt' r.fits
  simp only [runOp,root,n,width,Value.growth,bind,Except.bind,pure,Except.pure]
  by_cases small : r.n ≤ r.cap
  · simp [Request.ticket,Nat.sub_eq_zero_of_le small,Reference.request] at receipt
    obtain ⟨rfl,rfl⟩ := receipt
    simp [small,Request.dest,Nat.max_eq_right small]
  · unfold Request.ticket at receipt
    simp only [small,↓reduceIte,receipt,Request.dest,Nat.max_eq_left (Nat.le_of_not_ge small)]
    cases ok <;> rfl

private theorem Assigns.replace (h : Assigns p q) (r : Request) (m : Memory) :
    Returns p r.policy (h.clear.cert.cost.bound r.items.size + 3)
      ⟨q,6,state r r.dest r.items⟩ m true (r.args r.dest r.copied) (Truncate.discard m r.items.toList) := by
  let t : Truncate.Request := ⟨r.dest,r.items,0,m,r.policy⟩
  let s := state r r.dest r.items
  let cleared := state r r.dest #[]
  let after := Truncate.discard m r.items.toList
  have site : q.code[6]? = some (.step (.call h.clear.name [] [0] []) 7 9) := h.body.site 6
  have pass : ([0].map fun i => s[i]!).toArray = (Truncate.clear t).args := rfl
  have next := r.append (m:=after)
    (show liveAt cleared 1 = .ok (Store.slice r.data) from rfl)
    (show liveAt cleared 0 = .ok (.buffer r.dest #[]) from rfl)
    (by simpa [Request.dest] using Nat.le_max_left r.n r.cap)
  rw [Array.empty_append] at next
  have tail : Returns p r.policy 2 ⟨q,7,cleared⟩ after true (r.args r.dest r.copied) after :=
    ⟨_,(step (h.body.site 7) next).trans (ret (h.body.site 8)),rfl⟩
  exact h.clear.call site pass (h.clear.cert.executes t) (by change 1≤1;decide) rfl tail
def Assigns.cost (h : Assigns p q) : Adapter.Cost :=
  ⟨h.clear.cert.cost.fixed + 7,h.clear.cert.cost.rate⟩

theorem Assigns.executes (h : Assigns p q) (r : Request) : r.assign.runs p q (h.cost.bound r.assign.units) := by
  by_cases same : r.n = r.items.size
  · simp only [Request.assign,same,↓reduceIte,Request.call,Adapter.Call.runs,Assigns.cost,
      Adapter.Cost.bound,Nat.mul_zero,Nat.add_zero]
    have begin_ := h.start r (fuel:=2)
    rw [if_pos same] at begin_
    have tail : Returns p r.policy 2 ⟨q,3,first r⟩ r.mem true (r.args r.cap r.copied) r.mem :=
      ⟨_,(step (h.body.site 3) (overwrite r same)).trans (ret (h.body.site 4)),rfl⟩
    exact (tail.before begin_).extend (by omega)
  generalize reply : r.ticket = ticket
  obtain ⟨ok,m⟩ := ticket
  have grant := reserve r reply
  cases ok <;> simp only [Request.assign,same,reply,Bool.false_eq_true,↓reduceIte,Request.call,
    Adapter.Call.runs,Assigns.cost,Adapter.Cost.bound,Nat.mul_zero,Nat.add_zero] at grant ⊢
  · have begin_ := h.start r (fuel:=2)
    rw [if_neg same] at begin_
    have tail : Returns p r.policy 2 ⟨q,5,first r⟩ r.mem false (r.args r.cap r.items) m :=
      ⟨_,(step (h.body.site 5) grant).trans (ret (h.body.site 9)),rfl⟩
    exact (tail.before begin_).extend (by omega)
  · have begin_ := h.start r (fuel:=h.clear.cert.cost.bound r.items.size + 4)
    rw [if_neg same] at begin_
    have done := ((h.replace r m).before (step (h.body.site 5) grant)).before begin_
    exact done.extend (by unfold Adapter.Cost.bound;omega)

def assign? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Request.assign p q) := do
  let w ← Worker.find? p q 6 (Truncate.clear? p)
  let b ← body? q (code w.name) 2
  let h : Assigns p q := ⟨w,b.down⟩
  return ⟨h.cost,h.executes⟩
end Vive.Core.Reference.Library.Collection.Dense.Batch
