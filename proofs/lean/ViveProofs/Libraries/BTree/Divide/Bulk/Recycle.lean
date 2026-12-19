-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Bulk.Bank

namespace ViveProofs.Libraries.BTree.Divide.Bulk

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v dst : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

private theorem push (g : Layout p q) (x : Entry.Needle v)
    (space : (moving x).n≤dst.links.size) (saved : (moving x).Saved 0 base dst.links)
    (lo : i<(moving x).n) (room : v.cells.size≤l.size)
    (more : Runs p pol q m P 36
      (recycle x dst w (l.write ((moving x).slot i) head) cells stop ((moving x).slot i+1) (i+1))) :
    Runs p pol q m P 37 (recycle x dst w l cells stop head i) := by
  let j := (moving x).slot i
  have available : j<l.size := Nat.lt_of_lt_of_le ((moving x).inside lo) room
  have fits : j<UInt64.size := v.slot_fit ((moving x).live lo)
  have index : i<UInt64.size := Nat.lt_trans lo (moving x).fit
  intro s
  refine At.set (g.body.site 37) i.toUInt64 rfl ?_
  refine At.borrow (g.body.site 38) (.owner dst.links.id_ dst.links.table) rfl ?_
  refine load dst.links (g.body.site 39) (Nat.lt_of_lt_of_le lo space) index (saved.map _ (by omega) lo) rfl rfl ?_
  refine Resident.dropRef (g.body.site 40) (.owner dst.links.id_ dst.links.table) rfl ?_
  refine At.set (g.body.site 41) head.toUInt64 rfl ?_
  refine Indices.store (j:=head) (g.body.site 42) l rfl rfl rfl available fits ?_
  refine At.bin (g.body.site 43) (add j 1) rfl ?_
  refine At.bin (g.body.site 44) (add i 1) rfl (At.jump (g.body.site 45) ?_)
  exact At.rebase more rfl

theorem stack (g : Layout p q) (x : Entry.Needle v)
    (space : (moving x).n≤dst.links.size) (saved : (moving x).Saved 0 base dst.links)
    (slots : Insert.SlotsReady v old_) (gone : (moving x).Drained 0 cells) (linked : Linked x links)
    (done : ∀ l xs, Holes (moving x) cells (moving x).n l xs → Runs p pol q m P 46
      (recycle x dst w l cells stop (Insert.head xs) (moving x).n)) :
    Runs p pol q m P 36 (recycle x dst w links cells stop v.free.toNat 0) := by
  have go : ∀ n i l xs, i+n=(moving x).n → Holes (moving x) cells i l xs →
      Runs p pol q m P 36 (recycle x dst w l cells stop (Insert.head xs) i) := by
    intro n
    induction n with
    | zero =>
      intro i l xs eq holes s
      have end_ : i=(moving x).n := eq
      subst i
      refine At.lt (g.body.site 36) (moving x).fit (moving x).fit rfl rfl (by omega) ?_
      exact fun _ => done l xs holes s
    | succ n ih =>
      intro i l xs eq holes s
      have lo : i<(moving x).n := by omega
      have room : v.cells.size≤l.size := by rw [holes.same.size];exact slots.links
      have more := ih (i+1) _ _ (by omega) (holes.push slots gone lo)
      refine At.lt (g.body.site 36) (Nat.lt_trans lo (moving x).fit) (moving x).fit rfl rfl ?_ (by omega)
      exact fun _ => push g x space saved lo room more s
  rw [slots.free]
  exact go _ 0 _ old_ (Nat.zero_add _) (.start slots gone linked)

end ViveProofs.Libraries.BTree.Divide.Bulk
