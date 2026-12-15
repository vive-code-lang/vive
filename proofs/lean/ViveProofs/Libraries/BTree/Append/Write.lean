-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Bank

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort

def selected (right : Bool) (res : Arena) (dst : Dense) (a : Side v i) (b : Side w j) (item other : Option Value) :=
  if right then bank res dst a b other item else bank res dst a b item other

theorem store (g : Layout p q key) (right : Bool)
    (site : q.code[pc]? = some (.step (.call g.put.name [] [13,pairSlot right] []) y y))
    (dst : Dense) (ok : dst.CanPush k) (val : Value) (a : Side v i) (b : Side w j)
    (more : Runs p pol q m P y (selected right res (dst.push k val ok) a b none other)) :
    Runs p pol q m P pc (selected right res dst a b (some (.record [k,val])) other) := by
  obtain ⟨_,ran⟩ := Put.worker (p:=p) (pol:=pol) (m:=m) g.write dst ok val
  let write := fun u : Bank => (u.set 13 (some (dst.push k val ok).entries)).set (pairSlot right) none
  intro s
  refine At.call g.put site write ran (by cases right <;> rfl) (restore_pair (by cases right <;> rfl)) ?_
  exact At.rebase (fun _ => more s) (by cases right <;> rfl)

theorem jump (site : q.code[pc]? = some (.jump y)) (more : Runs p pol q m P y frame) :
    Runs p pol q m P pc frame := fun s => At.jump site (more s)

end ViveProofs.Libraries.BTree.Append
