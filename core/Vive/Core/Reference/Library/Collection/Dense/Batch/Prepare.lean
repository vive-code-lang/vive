-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Compaction.Truncate
import Vive.Core.Reference.Library.Call

/-! Before a write crosses the initialized boundary, check both the
    destination boundary and the reserved capacity, then trim once. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Batch.Prepare
open Machine Library.Compaction
structure Request extends Truncate.Request where
  stop : UInt64
  fit : cap < 2^64
  valid : items.size ≤ cap

namespace Request
variable (r : Request)
def ok := decide (r.length.toNat ≤ r.items.size ∧ r.stop.toNat ≤ r.cap)
def args (items : Array Value) := (Truncate.args r.cap items r.length).push (word r.stop)
def prefix_ := Truncate.kept r.items r.length
def after := Truncate.discard r.mem (r.items.toList.drop r.length.toNat)
def units := if r.ok then r.items.size-r.length.toNat else 0
def spec : Adapter.Call :=
  ⟨r.args r.items,r.mem,r.policy,r.units,r.ok,r.args (if r.ok then r.prefix_ else r.items),
    if r.ok then r.after else r.mem⟩
end Request

private def code (trim : String) : List Instr :=
  [.step (.len 3 0) 1 1,.step (.cmp .le (.reg 1) (.reg 3)) 2 6,
   .step (.capacity 4 0) 3 3,.step (.cmp .le (.reg 2) (.reg 4)) 4 6,
   .step (.call trim [] [0,1] []) 5 6,.ret true,.ret false]

structure Prepares (p : Checked) (q : CheckedProc) where
  trim : Worker p (fun q => PLift (Truncate.Certificate q))
  body : Body q (code trim.name) 2

private def work (r : Request) (xs : Array Value) (cap : Option Value) : Slots :=
  ((r.args xs).push (word r.items.size.toUInt64)).push cap
private abbrev ready (r : Request) (xs : Array Value) := work r xs (word r.cap.toUInt64)

private theorem Prepares.trimmed (h : Prepares p q) (r : Request) :
    Returns p r.policy (3*(r.items.size-r.length.toNat)+6) ⟨q,4,ready r r.items⟩ r.mem
      true (r.args r.prefix_) r.after := by
  have site : q.code[4]? = some (.step (.call h.trim.name [] [0,1] []) 5 6) := h.body.site 4
  have pass : ([0,1].map fun i => (ready r r.items)[i]!).toArray = Truncate.args r.cap r.items r.length := rfl
  have result := Truncate.Certificate.truncate (p:=p) (policy:=r.policy) (m:=r.mem)
    h.trim.cert.down r.cap r.items r.length
  have tail : Returns p r.policy 1 ⟨q,5,ready r r.prefix_⟩ r.after true (r.args r.prefix_) r.after :=
    ⟨_,ret (h.body.site 5),rfl⟩
  exact h.trim.call site pass result (by change 2≤2;decide) rfl tail

theorem Prepares.executes (h : Prepares p q) (r : Request) : r.spec.runs p q (10+3*r.units) := by
  let first := ((r.args r.items).push none).push none
  let len := work r r.items none
  let cap := ready r r.items
  have size : runOp r.policy first r.mem (.len 3 0) = .ok ⟨true,len,r.mem⟩ := rfl
  have capacity : runOp r.policy len r.mem (.capacity 4 0) = .ok ⟨true,cap,r.mem⟩ := rfl
  have bound : runOp r.policy len r.mem (.cmp .le (.reg 1) (.reg 3)) =
      .ok ⟨decide (r.length.toNat ≤ r.items.size),len,r.mem⟩ := by
    rw [←cmp_le r.length.toNat_lt (Nat.lt_of_le_of_lt r.valid r.fit),show r.length.toNat.toUInt64=r.length from UInt64.ofNat_toNat]
    rfl
  have room : runOp r.policy cap r.mem (.cmp .le (.reg 2) (.reg 4)) =
      .ok ⟨decide (r.stop.toNat ≤ r.cap),cap,r.mem⟩ := by
    rw [←cmp_le r.stop.toNat_lt r.fit,show r.stop.toNat.toUInt64=r.stop from UInt64.ofNat_toNat]
    rfl
  unfold Request.spec Adapter.Call.runs Machine.frame
  rw [entry_vacant_locals h.body.vacant]
  by_cases from_ : r.length.toNat ≤ r.items.size
  · by_cases to_ : r.stop.toNat ≤ r.cap
    · simp only [Request.units,Request.ok,from_,to_,and_self,decide_true,↓reduceIte] at bound room ⊢
      have done := (h.trimmed r).before (step (h.body.site 3) room)
      exact (((done.before (step (h.body.site 2) capacity)).before
        (step (h.body.site 1) bound)).before (step (h.body.site 0) size)).extend (by omega)
    · simp only [Request.units,Request.ok,from_,to_,and_false,decide_true,decide_false,
        Bool.false_eq_true,↓reduceIte] at bound room ⊢
      exact ⟨cap,(step (h.body.site 0) size).trans ((step (h.body.site 1) bound).trans
        ((step (h.body.site 2) capacity).trans ((step (h.body.site 3) room).trans (ret (h.body.site 6))))),rfl⟩
  · simp only [Request.units,Request.ok,from_,false_and,decide_false,Bool.false_eq_true,↓reduceIte] at bound ⊢
    exact ⟨len,(step (h.body.site 0) size).trans ((step (h.body.site 1) bound).trans (ret (h.body.site 6))),rfl⟩

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Prepares p q) := do
  let w ← Worker.find? p q 4 Truncate.read?
  let b ← body? q (code w.name) 2
  return ⟨w,b.down⟩
end Vive.Core.Reference.Library.Collection.Dense.Batch.Prepare
