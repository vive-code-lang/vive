-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Vacant.Find
import ViveProofs.Libraries.BTree.Entry.Ticket.Exchange

namespace ViveProofs.Libraries.BTree.Insert.Vacant

open Vive.Core Reference Library IndexedSort
open Entry.Ticket (vacant)
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Entry.Needle v}

theorem recover (g : Entry.Ticket.Layout p q v.projection) (ready : Available v) (miss : x.rank=none) :
    ∃ fuel a i, Returns p pol fuel (Machine.frame q (Entry.Ticket.args x)) m false
      (Entry.Ticket.result x true (.vacant a i)) m ∧ Ticket x a i := by
  obtain ⟨_,a,i,ran,hit⟩ := find (m:=m) (pol:=pol) g.inner ready miss
  obtain ⟨n,run⟩ := Entry.Ticket.complete g x .absent ran
  exact ⟨n,a,i,run,hit⟩

inductive Result (x : Entry.Needle v) : Bool → Slots → Prop where
  | hit (yes : x.rank=some i) :
      Result x true #[some (Entry.Ticket.Exchange.updated x yes).object,none,some (v.key i),none]
  | miss (valid : Ticket x a i) : Result x false #[none,none,none,some (vacant x a i)]

def exchanged (x : Entry.Needle v) (m : Memory) : Post := fun b ys final => Result x b ys ∧ final=m

theorem exchange (g : Entry.Ticket.Exchange.Layout p q v.projection) (ready : Available v) :
    Produces p pol (Machine.frame q (Entry.Ticket.Exchange.args x)) m (exchanged x m) := by
  cases eq : x.rank with
  | some i =>
    have shape : Valid v := by
      rcases ready.index with blank|⟨_,_,_,s⟩
      · have := blank.length;have := ((x.exact_ _).mp eq).1;omega
      exact s.toPlaced.valid
    refine (Entry.Ticket.Exchange.worker g x shape).weaken ?_
    rintro _ _ _ ⟨res,rfl⟩
    cases res with
    | hit yes _ => exact ⟨.hit yes,rfl⟩
    | miss no _ => rw [no] at eq;cases eq
  | none =>
    obtain ⟨_,a,i,ran,hit⟩ := recover (m:=m) (pol:=pol) g.lookupJob ready eq
    let u := (Bank.empty.set 0 (some v.object)).set 1 (some x.needle)
    refine Produces.start g.body (n:=7) (s:=u) ?_ rfl
    refine At.call g.lookup (g.body.site 0) (fun z => ((z.set 0 none).set 1 none).set 3 (some (vacant x a i))) ran rfl
      (restore_three rfl) ?_
    exact At.finish (g.body.site 5) #[none,none,none,some (vacant x a i)] rfl ⟨.miss hit,rfl⟩

end ViveProofs.Libraries.BTree.Insert.Vacant
