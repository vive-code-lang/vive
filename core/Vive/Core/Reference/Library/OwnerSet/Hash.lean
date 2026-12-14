-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerSet.Model
import Vive.Core.Reference.Library.OwnerKey.Hash

/-! Dense growth hashes loaned residents. Compaction temporarily
    borrows each transferred key through the same hash pipeline. -/
namespace Vive.Core.Reference.Library.OwnerSet
open ContentKey
variable {K : Type} [ContentKey K] [Inhabited K]
open Adapter

private def env (x : WordSet.Hash.Input K) : Env Unit Unit where
  object _ := stored x.w
  scalar _ := digest x.w
  units := units x.w
  policy := x.policy
  memory _ := x.m
private def frame (view done : Bool) : Structured Unit Unit :=
  #[.object (if view then .ref (.atom ()) else .atom ()),.word (if done then .ref () else .lit 0)]

variable [Operations K] [DecidableEq Instr]
private def worker (p : Checked) : Summarize (World.structured (env (K:=K))) p := fun q f m => do
  if h : f=frame true false then
    let c ← OwnerKey.Hash.read? (K:=K) (some 0) p q
    return ⟨true,frame true true,m,c.cost,false,fun x => by
      rw [h];exact c.executes ⟨x.w,x.policy,x.m⟩,by intro h;contradiction⟩
  none

instance : WordSet.Hash.Select K where
  read? view p q := match view with
    | true => do
      let c ← OwnerKey.Hash.read? (K:=K) (some 0) p q
      return ⟨c.cost,fun x => c.executes ⟨x.w,x.policy,x.m⟩⟩
    | false => do
      let reader : Reader (World.structured (env (K:=K))) p := {primitive:=structured? env,worker:=worker p}
      let c ← reader.check q (frame false false) (frame false true) true
      return ⟨c.cost,fun x => c.executes x⟩

end Vive.Core.Reference.Library.OwnerSet
