-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Allocation.Ledger

/-! An atomic construction stages requests in order and disposes
    the successful prefix in reverse if any request is refused.
    Its exact final ledger follows from that prefix. -/
namespace Vive.Core.Reference.Library.Collection

namespace Bundle

structure Receipt where
  granted : List Order
  denied : Option Order
  mem : Memory
def Receipt.ok (r : Receipt) := r.denied.isNone
def Receipt.add (r : Receipt) (d : Order) (id : Nat) :=
  {r with granted:=d::r.granted,mem:=if r.ok then r.mem else d.refund r.mem id}
def issue (policy : RunPolicy) (m : Memory) : List Order → Receipt
  | [] => ⟨[],none,m⟩
  | d::ds =>
    if d.admit policy m then (issue policy (d.pay m true) ds).add d m.owners
    else ⟨[],some d,d.pay m false⟩

def balance (m : Memory) (granted : List Order) (denied : Option Order) :=
  {m with
    attempts := m.attempts+attempts granted+attempts denied.toList
    held := if denied.isNone then m.held+size granted else m.held
    owners := m.owners+serial granted
    released := if denied.isNone then m.released else m.released ++ (ids m.owners granted).reverse.toArray}
def balanced (m : Memory) (r : Receipt) := r.mem=balance m r.granted r.denied
private theorem rev (d : Order) (i) : (d.ids i).reverse=d.ids i := by unfold Order.ids; split <;> rfl
private theorem combine (h : balanced (d.pay m true) r) : balanced m (r.add d m.owners) := by
  unfold balanced Receipt.add
  dsimp only
  rw [h]
  unfold Receipt.ok
  cases r.denied <;>
    simp [balance,Order.pay,Order.refund,size,ids,attempts,serial,rev,List.reverse_append,Array.append_assoc,Nat.add_assoc]
theorem ledger (policy : RunPolicy) (m : Memory) (ds : List Order) : balanced m (issue policy m ds) := by
  induction ds generalizing m with
  | nil => rfl
  | cons d ds ih =>
    rw [issue]; split
    · exact combine (ih _)
    · simp [balanced,balance,ids,attempts,serial,Order.pay]

def allowed (policy : RunPolicy) (m : Memory) : List Order → Prop
  | [] => True | d::ds => d.admit policy m ∧ allowed policy (d.pay m true) ds
def advance (m : Memory) (gs : List Order) := gs.foldl (fun v d => d.pay v true) m
def prefix_ (p : RunPolicy) (m : Memory) (ds : List Order) (r : Receipt) :=
  allowed p m r.granted ∧
    match r.denied with
    | none => r.granted=ds
    | some d => ∃ rest, ds=r.granted ++ (d::rest) ∧ d.admit p (advance m r.granted)=false

theorem firstDenied (p : RunPolicy) (m : Memory) (ds : List Order) : prefix_ p m ds (issue p m ds) := by
  induction ds generalizing m with
  | nil => exact ⟨True.intro,rfl⟩
  | cons d ds ih =>
    rw [issue]; split
    · rename_i ok
      let res := issue p (d.pay m true) ds
      obtain ⟨all,h⟩ := ih (d.pay m true)
      refine ⟨⟨ok,all⟩,?_⟩
      simp only [Receipt.add,List.cons_append,advance,List.foldl_cons]
      cases e : res.denied
      · rw [e] at h
        exact congrArg (List.cons d) h
      · rw [e] at h
        obtain ⟨tail,eq,deny⟩ := h
        exact ⟨tail,congrArg (List.cons d) eq,deny⟩
    · rename_i bad
      exact ⟨True.intro,ds,rfl,Bool.eq_false_iff.mpr bad⟩

theorem success (ok : (issue p m orders).ok) :
    (issue p m orders).mem={m with attempts:=m.attempts+attempts orders,held:=m.held+size orders,owners:=m.owners+serial orders} := by
  have d : (issue p m orders).denied=none := Option.isNone_iff_eq_none.mp ok
  have all := (firstDenied p m orders).2
  simp only [d] at all
  rw [ledger,d,all]; rfl

theorem rollback (bad : (issue p m orders).denied=some blocked) :
    let gs := (issue p m orders).granted
    (issue p m orders).mem={m with
      attempts:=m.attempts+attempts gs+1
      owners:=m.owners+serial gs
      released:=m.released++(List.range' m.owners (serial gs)).reverse.toArray} := by
  obtain ⟨_,h⟩ := firstDenied p m orders
  simp only [bad] at h
  obtain ⟨_,_,denied⟩ := h
  have nz : blocked.size≠0 := by intro z; simp [Order.admit,z] at denied
  dsimp only
  rw [ledger,bad]
  simp [balance,consecutive,attempts,Order.attempts,nz]

end Bundle

end Vive.Core.Reference.Library.Collection
