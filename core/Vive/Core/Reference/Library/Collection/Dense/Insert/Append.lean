-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Insert.Room

/-! After successful growth the final put consumes exactly the offer. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Insert
open Machine

private def appendCode (room : String) : List Instr :=
  [.step (.call room [] [0] []) 1 3,.step (.put 0 1) 2 3,.ret true,.ret false]

structure Appends (p : Checked) (q : CheckedProc) where
  capacity : Worker p (RoomWorker p)
  body : Body q (appendCode capacity.name) 0

def Appends.read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Appends p q) := do
  let capacity ← Worker.find? p q 0 (RoomWorker.read? p)
  let body ← body? q (appendCode capacity.name) 0
  return ⟨capacity,body.down⟩

theorem Appends.executes (h : Appends p q) (r : Request) : (ordinary false r).runs p q 14 := by
  simp only [ordinary,Bool.false_eq_true,↓reduceIte,Nat.le_refl,Adapter.Call.runs]
  rw [frame,entry_vacant_locals h.body.vacant]
  let before := slots r.cap r.items none r.item
  let ready := slots (room r).cap r.items none r.item
  let placed := slots (room r).cap (insertAt r.items r.items.size r.item) none none
  have site : q.code[0]?=some (.step (.call h.capacity.name [] [0] []) 1 3) := h.body.site 0
  have pass : ([0].map fun i => before[i]!).toArray = owner r r.cap := rfl
  have tail : Returns p r.policy 2 ⟨q,if (room r).ok then 1 else 3,ready⟩ (room r).mem
      (room r).ok (if (room r).ok then placed else before) (room r).mem := by
    cases ready_ : (room r).ok
    · have cap := refusal r (by simp [ready_])
      simp only [Bool.false_eq_true,↓reduceIte,ready,cap]
      exact ⟨_,ret (h.body.site 3),rfl⟩
    · have push := put_at (policy:=r.policy) (mem:=(room r).mem)
        (show liveAt ready 0=.ok (.buffer (room r).cap r.items) from rfl)
        (show liveAt ready 1=.ok r.item from rfl)
      rw [if_pos (sufficient r ready_).1] at push
      simp only [↓reduceIte,placed,last]
      exact ⟨_,(step (h.body.site 1) push).trans (ret (h.body.site 2)),rfl⟩
  exact h.capacity.call site pass (h.capacity.cert.executes r) (by change 1 ≤ 1;decide) rfl tail

def append? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (ordinary false) p q) := do
  let h ← Appends.read? p q
  return ⟨⟨14,0⟩,fun r => by simpa [Adapter.Cost.bound] using h.executes r⟩
end Vive.Core.Reference.Library.Collection.Dense.Insert
