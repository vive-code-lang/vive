-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Priority.Core
import ViveProofs.Libraries.BinaryHeap.Edit.Enter
import ViveProofs.Libraries.BinaryHeap.Edit.Exit

namespace ViveProofs.Libraries.Authored.Catalog.Priority.Editing

open Vive.Core Reference Library
open Ordered (Budget reader keyed)
open BinaryHeap (object)

open BinaryHeap

structure Peek extends Budget where
  cap : Nat
  values : List Value

def exposed (x : Peek) :=
  x.toBudget.exact_ (Edit.args x.cap x.values) (!x.values.isEmpty) (Edit.checkout x.cap x.values) x.mem

def enter := reader
  ⟨"BinaryHeap.Edit.enter","An owning peek guard","Moves the root out and opens an edit cursor on the other residents",
    "An empty guard is returned intact","Preserves all residents, capacity and memory"⟩
  exposed (fun _ q => body? q Edit.enterCode 3) (fun w x => x.toBudget.proved (Edit.enter w.down x.cap x.values))

structure Editing (k : StructuralKeys.Plan) extends Peek where
  tail : Edit.Valid k values

structure Offer (k : StructuralKeys.Plan) extends Editing k where
  root : Value
  key : k.Ready root

def offered : Keyed.Model Offer := fun k x => x.toBudget.spec (Edit.offered x.cap x.values x.root)
  (Edit.post k x.cap x.values x.root x.mem)
def close (rs : List Record) (ty : Ty) := keyed rs ty
  ⟨"BinaryHeap.Edit.close","An edit cursor opened on a max-heap and a replacement ready for the declared order",
    "Fills the root vacancy with the replacement and restores heap order by exchanging residents",
    "Always succeeds","Keeps every other resident, capacity and memory"⟩
  offered Edit.close? (fun g x => Edit.close g x.cap x.tail x.key)

def removed : Keyed.Model Editing := fun k x => x.toBudget.spec (Edit.consumed x.cap x.values)
  (Edit.settled k x.cap (Edit.relocate x.values) x.mem)
def pop (rs : List Record) (ty : Ty) := keyed rs ty
  ⟨"BinaryHeap.Edit.pop","An edit cursor opened on a max-heap",
    "Closes without the removed root, relocating the final resident when present and restoring heap order",
    "Always succeeds","Keeps every remaining resident, capacity and memory"⟩
  removed Edit.pop? (fun g x => Edit.pop g x.cap x.tail)

end ViveProofs.Libraries.Authored.Catalog.Priority.Editing
