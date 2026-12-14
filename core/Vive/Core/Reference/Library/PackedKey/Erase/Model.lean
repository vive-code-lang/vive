-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerMap.Lookup
import Vive.Core.Reference.Library.PackedKey.Equal
import Vive.Core.Reference.Library.PackedKey.Borrow.Read
import Vive.Core.Reference.Library.WordMap.Remove.Read

/-! Resolve a byte view to the original resident before deletion.
    The probe cursor then has the position expected by the shared
    removal and backward-shift reader. -/
namespace Vive.Core.Reference.Library.PackedKey.Erase
open Adapter WordMap.Remove
abbrev Request := Probe.Input
def remove (x : Request) : WordMap.Borrow.Request Key :=
  ⟨x.table,x.valid,x.read,x.key,x.r.policy,x.r.mem⟩
def found (x : Request) := (remove x).hit.isSome
abbrev Input := Adapter.Sample found
def sample (x : Input b) : WordMap.Remove.Sample b Key :=
  ⟨remove x.val,(remove x.val).hit.getD 0,by
    change (remove x.val).hit=if b then some ((remove x.val).hit.getD 0) else none
    have h : (remove x.val).hit.isSome=b := x.property
    cases e : (remove x.val).hit <;> simp_all⟩

def spec (pair : Bool) (x : Request) : Call :=
  let c := WordMap.Remove.spec pair false (remove x)
  {c with args:=c.args.set! 1 x.view,out:=c.out.set! 1 x.view}

def env (b : Bool) (x : Input b) : Env Mark Store :=
  let v := values false (sample x)
  {v with scalar:=fun k => if k=.hash then ContentKey.digest x.val.key else v.scalar k,
          object:=fun k => if k=.query then .byteView x.val.r.view else v.object k}

abbrev world (b : Bool) := World.structured (env b)
def bytes : WordMap.Remove.Slot := .object (.atom .query)
def pattern (pair b : Bool) : Pattern Mark Part :=
  let fields (hit : Bool) :=
    let value := if hit then .object (.atom .value) else Symbol.vacant
    if pair then #[map hit,bytes,if hit then .object (.atom .key) else .vacant,value]
    else #[map hit,bytes,value]
  ⟨fields false,b,fields b,if b && !pair then 1 else 0⟩

theorem meaning (pair b : Bool) (x : Input b) :
    (pattern pair b).eval (world b x)=spec pair x.val := by
  unfold spec WordMap.Remove.spec
  rw [show remove x.val=(sample x).toRequest from rfl]
  dsimp only
  rw [←physical (words:=false) (sample x),(sample x).lookup]
  cases b <;>cases pair <;>rfl

theorem cursor (x : Input b) : x.val.search.cursor=(sample x).pos := x.val.valid.aligned x.val.key

theorem lookup (x : Input b) : x.val.answer.isSome=b := by
  unfold Probe.Input.answer Probe.Input.search
  rw [x.val.valid.canonical,Option.isSome_map']
  exact x.property

end Vive.Core.Reference.Library.PackedKey.Erase
