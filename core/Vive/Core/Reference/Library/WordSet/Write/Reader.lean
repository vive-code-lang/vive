-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Results
import Vive.Core.Reference.Library.WordSet.Write.Tests
import Vive.Core.Reference.Library.WordSet.Write.Calls
import Vive.Core.Reference.Library.WordSet.Write.Update

/-! Check every ordinary reserve and insertion path. The
    proof includes source-level key retention, result tags and
    payloads as well as both low-level owner transitions. -/
namespace Vive.Core.Reference.Library.WordSet.Write

open Adapter
private def metric (k : Path b) : WordDeque.Image.Metrics (model k) (.row false) :=
  ⟨fun x => x.val.t.row,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
private def edit : (b : Bool) → (k : Path b) → (op : Op) → (f : Frame) → (m : Nat) → Option (Adapter.Effect (env k) op f m)
  | true,k,op,f,m => if h : k.adds then place? k h op f m else none
  | _,_,_,_,_ => none
private def paths (p : Checked) (b : Bool) : Cases (spec b) (Path b) Mark Part p where
  all := all b
  covers := covers b
  classify := path b
  world := env
  pattern := pat
  meaning := meaning
  reader k := {
    compare := compare b k
    calculate := calculate b k
    worker := worker p b k
    primitive op f m := (metric k).effect? op f m <|> edit b k op f m <|> structured? (model k) op f m }

structure Certificate (p : Checked) (proc : CheckedProc) (insert : Bool) where
  shape : Read.Shape proc false true
  worker : Implementation (spec insert) p proc
def certify? (p : Checked) (proc : CheckedProc) (insert : Bool) : Option (Certificate p proc insert) :=
  if h : Read.Shape proc false true then ((paths p insert).certify? proc).map (Certificate.mk h) else none

end Vive.Core.Reference.Library.WordSet.Write
