-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Results
import Vive.Core.Reference.Library.WordSet.Write.Tests
import Vive.Core.Reference.Library.WordSet.Write.Calls
import Vive.Core.Reference.Library.WordSet.Write.Update

/-! Check every ordinary reserve and insertion path. The
    proof includes source-level key retention, result tags and
    payloads as well as both low-level owner transitions. -/
namespace Vive.Core.Reference.Library.WordSet.Write
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]

open Adapter
private def metric (k : Path b) : WordDeque.Image.Metrics (model (K:=K) k) (.row false) K :=
  ⟨fun x => x.val.t.row,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
private def edit : (b : Bool) → (k : Path b) → (op : Op) → (f : Frame) → (m : Nat) → Option (Adapter.Effect (env K k) op f m)
  | true,.same,.drop i,f,0 =>
    if h : f.object? i=some (.atom .offer) then
      some ⟨true,f.set! i .vacant,2,fun x => by
        have v : liveAt ((env K .same x).slots f) i=.ok (WordDeque.Resident.value x.val.query) := (env K .same x).held h
        dsimp only;rw [runOp,v,Env.put];rfl⟩ else none
  | true,k,op,f,m => if h : k.adds then place? k h op f m else none
  | _,_,_,_,_ => none
def paths [Hash.Select K] [Find.Compare K] (p : Checked) (b discard : Bool) : Cases (spec (K:=K) b discard) (Path b) Mark Part p where
  all := all b
  covers := covers b
  classify := path b
  world := env K
  pattern := pat discard
  meaning := meaning discard
  reader k := {
    compare := compare b k
    calculate := calculate b k
    worker := worker p b k
    primitive op f m := (metric k).effect? op f m <|> edit b k op f m <|> structured? (model (K:=K) k) op f m }

end Vive.Core.Reference.Library.WordSet.Write
