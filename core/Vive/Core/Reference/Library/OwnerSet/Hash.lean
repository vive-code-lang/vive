-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerSet.Model
import Vive.Core.Reference.Library.OwnerKey.Hash

/-! Dense growth hashes loaned residents. Compaction temporarily
    borrows each transferred key through the same hash pipeline. -/
namespace Vive.Core.Reference.Library.OwnerSet
open OwnerKey (Key)
open Adapter

private def env (x : WordSet.Hash.Input Key) : Env Unit Unit where
  object _ := x.w.owner
  scalar _ := x.w.hash
  units := x.w.cells.size
  policy := x.policy
  memory _ := x.m
private def frame (view done : Bool) : Structured Unit Unit :=
  #[.object (if view then .ref (.atom ()) else .atom ()),.word (if done then .ref () else .lit 0)]

variable [DecidableEq Instr]
private def worker (p : Checked) : Summarize (World.structured env) p := fun q f m => do
  if h : f=frame true false then
    let c ← OwnerKey.Hash.read? (some 0) p q
    return ⟨true,frame true true,m,c.cost,false,fun x => by
      rw [h];exact c.executes ⟨x.w,x.policy,x.m⟩,by intro h;contradiction⟩
  none

instance : WordSet.Hash.Select Key where
  read? view p q := match view with
    | true => do
      let c ← OwnerKey.Hash.read? (some 0) p q
      return ⟨c.cost,fun x => c.executes ⟨x.w,x.policy,x.m⟩⟩
    | false => do
      let reader : Reader (World.structured env) p := {primitive:=structured? env,worker:=worker p}
      let c ← reader.check q (frame false false) (frame false true) true
      return ⟨c.cost,fun x => c.executes x⟩

end Vive.Core.Reference.Library.OwnerSet
