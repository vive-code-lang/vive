-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetScan.Scan

/-! Opening starts at zero. Closing a visit restores exactly the slot
    vacated by its step. Closing the cursor also works before exhaustion. -/
namespace Vive.Core.Reference.Library.SetScan.Owning
open Adapter Walk

def edge (init : Bool) (x : Request) : Call :=
  let move := fun a b => Call.mk #[some a,none] x.mem x.policy 0 true #[none,some b] x.mem
  if init then move x.t.owner (x.t.cursor 0) else move (x.t.cursor x.start) x.t.owner
private def pattern (init : Bool) : Pattern Mark Part :=
  let move := fun (a b : Part) => Pattern.mk #[a.symbol,.vacant] true #[.vacant,b.symbol] 0
  if init then move (owner false) (token false (.word (.lit 0))) else move (token false (num .slot)) (owner false)
def edge? (init : Bool) (p : Checked) (q : CheckedProc) : Option (Implementation (edge init) p q) := do
  let c ← (Walk.reader p .enter).check q (pattern init).args (pattern init).out true
  return ⟨c.cost,fun x => by cases init <;> exact c.executes ⟨⟨x,#[]⟩,trivial⟩⟩

def step (x : Request) := x.visit.call
abbrev Found := {x : Request // x.hit.2.isSome}
def resume (v : Found) : Call :=
  let x := v.val
  ⟨#[some x.visit.output,none],x.mem,x.policy,0,true,#[none,some (x.t.cursor x.stop.toUInt64)],x.mem⟩
private def selected (v : Found) := v.val.hit.2.getD (.word 0)
private theorem hit (v : Found) : v.val.hit.2=some (selected v) := by
  have := v.property
  unfold selected;cases e:v.val.hit.2 <;> simp_all
private def spot (v : Found) : Walk.Cursor := ⟨{v.val with start:=(v.val.stop-1).toUInt64},#[]⟩
private theorem position (v : Found) : (spot v).at_=v.val.stop-1 :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le ..) v.val.fits)
private theorem live (v : Found) : (spot v).head=some (selected v) := by
  unfold Cursor.head;rw [position]
  exact congrArg Option.join (v.val.occupied (hit v)).2
private theorem item (v : Found) : (spot v).item=selected v := by simp [Cursor.item,live]
private def input (v : Found) : Input .key :=
  ⟨spot v,by
    rw [position]
    exact (List.getElem?_eq_some_iff.mp (v.val.occupied (hit v)).2).choose,
   by rw [live,item]⟩
private def close : Pattern Mark Part := ⟨#[visit.symbol,.vacant],true,#[.vacant,(token false (num .next)).symbol],0⟩
private theorem meaning (v : Found) : close.eval (world .key (input v))=resume v := by
  have n : v.val.stop-1+1=v.val.stop := Nat.sub_add_cancel (v.val.occupied (hit v)).1
  have key : visit.value (env (spot v))=v.val.visit.output := by
    change Value.record [_,.word (v.val.stop-1).toUInt64,(spot v).item]=_
    simp only [Request.visit,hit,item]
    change Value.record [.record [.record [v.val.t.taken (spot v).at_,_,_,_,_],.word ((spot v).at_+1).toUInt64],_,_]=_
    rw [position];rfl
  have cur : (token false (num .next)).value (env (spot v))=v.val.t.cursor v.val.stop.toUInt64 := by
    change v.val.t.cursor ((spot v).at_+1).toUInt64=_
    rw [position,n]
  dsimp only [resume];rw [←key,←cur];rfl

def resume? (p : Checked) (q : CheckedProc) : Option (Implementation resume p q) := do
  let c ← (Walk.reader p .key).check q close.args close.out true
  return ⟨c.cost,fun v => by rw [←meaning v];exact c.executes (input v)⟩
end Vive.Core.Reference.Library.SetScan.Owning
