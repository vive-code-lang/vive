-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Model
import Vive.Core.Reference.Library.Adapter.Structure

/-! Shared map queries preserve the query and the map. A returned
    key comes from the matching bucket, independently of the query. -/
namespace Vive.Core.Reference.Library.MapProbe.Borrow
open Adapter

inductive Query where | has | get | pair | copy deriving DecidableEq

def call (q : Query) (view query : Value) (hit : Option MapScan.Pair)
    (policy : RunPolicy) (mem : Memory) (work : Nat) : Call :=
  let input := #[some view,some query,none]
  let make (a : Slots) (ok : Bool) (out : Slots) : Call := ⟨a,mem,policy,work,ok,out,mem⟩
  let val := hit.map (fun x => Value.reference x.value)
  match q with
  | .has => make input true #[some view,some query,word (if hit.isSome then 1 else 0)]
  | .copy => make input hit.isSome #[some view,some query,hit.map MapScan.Pair.value]
  | .get => make input hit.isSome #[some view,some query,val]
  | .pair => make (input.push none) hit.isSome #[some view,some query,hit.map (fun x => .reference x.key),val]

def pattern (q : Query) (b : Bool) (table query key value : Payload W V) : Pattern W (Payload W V) :=
  let view := Symbol.object (.ref table)
  let query := Symbol.object (.ref query)
  let args := #[view,query,.vacant]
  let held (x : Payload W V) := if b then .object (.ref x) else Symbol.vacant
  match q with
  | .has => ⟨args,true,#[view,query,.word (.lit (if b then 1 else 0))],0⟩
  | .copy => ⟨args,b,#[view,query,if b then value.symbol else .vacant],0⟩
  | .get => ⟨args,b,#[view,query,held value],0⟩
  | .pair => ⟨args.push .vacant,b,#[view,query,held key,held value],0⟩

end Vive.Core.Reference.Library.MapProbe.Borrow
