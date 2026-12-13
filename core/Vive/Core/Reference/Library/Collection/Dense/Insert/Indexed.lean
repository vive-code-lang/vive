-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Insert.Append

/-! Check the index before requesting storage. A successful request
    supplies the spare cell needed by reserved insertion. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Insert
open Machine

private def indexedCode (room place : String) : List Instr :=
  [.step (.len 3 0) 1 1,.step (.cmp .le (.reg 1) (.reg 3)) 2 5,
   .step (.call room [] [0] []) 3 5,.step (.call place [] [0,1,2] []) 4 5,.ret true,.ret false]
structure Inserts (p : Checked) (q : CheckedProc) where
  capacity : Worker p (RoomWorker p)
  place : Worker p (fun q => PLift (Certificate q))
  body : Body q (indexedCode capacity.name place.name) 1
def Inserts.read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Inserts p q) := do
  let capacity ← Worker.find? p q 2 (RoomWorker.read? p)
  let place ← Worker.find? p q 3 Insert.read?
  let body ← body? q (indexedCode capacity.name place.name) 1
  return ⟨capacity,place,body.down⟩

private def before (r : Request) (cap : Nat) := slots cap r.items r.index r.item
private def held (r : Request) (xs : Slots) := xs.push (word r.items.size.toUInt64)
private def placed (r : Request) := slots (room r).cap (insertAt r.items r.index.toNat r.item) r.index none

private theorem Inserts.enter (h : Inserts p q) (r : Request) :
    run p r.policy q r.mem (fuel+2) 0 (entrySlots q (before r r.cap)) =
      run p r.policy q r.mem fuel (if r.index.toNat≤r.items.size then 2 else 5) (held r (before r r.cap)) := by
  let f := (before r r.cap).push none
  let ready := held r (before r r.cap)
  have len : runOp r.policy f r.mem (.len 3 0) = .ok ⟨true,ready,r.mem⟩ := rfl
  have valid : runOp r.policy ready r.mem (.cmp .le (.reg 1) (.reg 3)) =
      .ok ⟨decide (r.index.toNat≤r.items.size),ready,r.mem⟩ := by
    rw [show decide (r.index.toNat≤r.items.size) = decide (r.index≤r.items.size.toUInt64) by
      simp [UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt r.valid r.fit)]];rfl
  rw [entry_vacant_locals h.body.vacant]
  change run p r.policy q r.mem (fuel+2) 0 f = _
  rw [step (h.body.site 0) len,if_pos rfl,step (h.body.site 1) valid]
  simp [ready]

private theorem Inserts.shift (h : Inserts p q) (r : Request)
    (inside : r.index.toNat ≤ r.items.size) (ok : (room r).ok) :
    Returns p r.policy (10+4*(r.items.size-r.index.toNat)) ⟨q,3,held r (before r (room r).cap)⟩
      (room r).mem true (placed r) (room r).mem := by
  obtain ⟨space,fit⟩ := sufficient r ok
  let next := {r with cap:=(room r).cap,mem:=(room r).mem,fit,valid:=Nat.le_of_lt space}
  have callee := Certificate.executes (p:=p) h.place.cert.down next
  simp only [spec,next,↓reduceIte,inside,space,and_self,Adapter.Call.runs] at callee
  let ready := before r (room r).cap
  let result := placed r
  have site : q.code[3]?=some (.step (.call h.place.name [] [0,1,2] []) 4 5) := h.body.site 3
  have pass : ([0,1,2].map fun i => (held r ready)[i]!).toArray=ready := rfl
  have tail : Returns p r.policy 1 ⟨q,4,held r result⟩ (room r).mem true result (room r).mem :=
    ⟨_,ret (h.body.site 4),rfl⟩
  exact (h.place.call site pass callee (by change 3≤3;decide) rfl tail).extend (by omega)

theorem Inserts.executes (h : Inserts p q) (r : Request) :
    (ordinary true r).runs p q (24+4*(ordinary true r).units) := by
  let start := held r (before r r.cap)
  by_cases inside : r.index.toNat≤r.items.size
  · let work := if (room r).ok then r.items.size-r.index.toNat else 0
    let ready := held r (before r (room r).cap)
    have site : q.code[2]?=some (.step (.call h.capacity.name [] [0] []) 3 5) := h.body.site 2
    have pass : ([0].map fun i => start[i]!).toArray=owner r r.cap := rfl
    have tail : Returns p r.policy (10+4*work) ⟨q,if (room r).ok then 3 else 5,ready⟩ (room r).mem
        (room r).ok (if (room r).ok then placed r else before r r.cap) (room r).mem := by
      cases yes : (room r).ok <;> simp only [work,yes,Bool.false_eq_true,↓reduceIte]
      · simp only [ready,refusal r (by simp [yes])]
        exact ⟨start,ret (h.body.site 5),rfl⟩
      · exact h.shift r inside yes
    have done := h.capacity.call site pass (h.capacity.cert.executes r) (by change 1≤1;decide) rfl tail
    have pre := h.enter (fuel:=11+1+(10+4*work)) r
    rw [if_pos inside] at pre
    simp only [ordinary,inside,↓reduceIte,Adapter.Call.runs]
    exact (done.before pre).extend (by unfold work;omega)
  · have pre := h.enter (fuel:=22) r
    rw [if_neg inside] at pre
    simp only [ordinary,inside,Bool.false_eq_true,↓reduceIte,Adapter.Call.runs]
    exact ⟨start,pre.trans (ret (h.body.site 5)),rfl⟩

def indexed? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (ordinary true) p q) := do
  let h ← Inserts.read? p q
  return ⟨⟨24,4⟩,h.executes⟩

def ordinary? [DecidableEq Instr] (indexed : Bool) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (ordinary indexed) p q) :=
  match indexed with
  | true => indexed? p q
  | false => append? p q

end Vive.Core.Reference.Library.Collection.Dense.Insert
