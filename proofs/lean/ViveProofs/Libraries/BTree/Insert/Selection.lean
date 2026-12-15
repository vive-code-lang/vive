-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Admission

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)
variable {v : Arena} {x : Entry.Needle v}

inductive Selection (x : Entry.Needle v) (pol : RunPolicy) (m : Memory) : Arena → Option Place → Memory → Prop where
  | denied (full_ : v.n=v.cells.size) (miss : x.rank=none) (bad : Grow.Receipt v pol m false u after) :
      Selection x pol m u none after
  | probe (full_ : v.n=v.cells.size) (yes : x.rank=some i) : Selection x pol m v (some (.resident (v.slot i))) m
  | prepared {u : Arena} (space : Admission x pol m u after) (stock : Stock u t h s) (done : Completed u.nodes w t z h d free)
      (hit : Located x w (d+1) 0 z pos) :
      Selection x pol m (arena u w done.edit.pool.width z.addr free) (some pos) after

variable {u : Arena}

theorem Selection.ready (r : Selection x pol m u pos after) (old : Available v) :
    Bindings v.toStore u.toStore ∧ Available u := by
  cases r with
  | denied _ _ bad =>
    obtain ⟨same,ready⟩ := bad.denial old
    exact ⟨by rw [same];exact .refl _,ready⟩
  | probe => exact ⟨.refl _,old⟩
  | prepared space stock done _ =>
    obtain ⟨holes,yes⟩ := old.slots
    exact ⟨space.same,⟨holes,(space.slots yes).index⟩,.inr ⟨_,_,_,done.stock stock⟩⟩

theorem Selection.hit (r : Selection x pol m u (some (.resident slot)) after) :
    ∃ i, x.rank=some i ∧ slot=v.slot i ∧ u.toStore=v.toStore ∧ after=m := by
  cases r with
  | probe _ yes => exact ⟨_,yes,rfl,rfl,rfl⟩
  | prepared space _ _ chosen =>
    cases chosen with
    | hit yes =>
      cases space with
      | spare _ => exact ⟨_,yes,rfl,rfl,rfl⟩
      | enlarged _ miss _ _ => rw [miss] at yes;cases yes

theorem Selection.leaf (r : Selection x pol m u (some (.leaf a i)) after) :
    x.rank=none ∧ u.n<u.cells.size ∧ ∃ z d free, Stock u z d free ∧ Hole u.nodes a i (d+1) z x.place := by
  cases r with
  | prepared space init done chosen =>
    cases chosen with
    | put miss rank hole =>
      rw [Nat.zero_add] at rank
      exact ⟨miss,space.room,_,_,_,done.stock init,rank ▸ hole⟩

def args (x : Entry.Needle v) (u : Arena) (pos : Option Place) :=
  #[some u.object,ref x.needle,pos.map Place.value]
def spec (x : Entry.Needle v) (pol : RunPolicy) (m : Memory) : Post :=
  fun b ys after => ∃ u pos, b=pos.isSome ∧ ys=args x u pos ∧ Selection x pol m u pos after

end ViveProofs.Libraries.BTree.Insert
