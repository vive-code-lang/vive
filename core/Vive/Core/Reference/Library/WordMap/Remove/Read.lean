-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Reader
import Vive.Core.Reference.Library.Adapter.Cases

/-! Pair removal transfers the resident key and value. Value-only
    removal releases the stored key and keeps the borrowed query. -/
namespace Vive.Core.Reference.Library.WordMap.Remove
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

def spec (pair : Bool) (x : Borrow.Request K) : Call :=
  let read := x.read
  let fields := fun (t : Table K) k v => if pair then #[some (t.owner read),some (.reference (KeyForm.stored x.query)),k,v]
    else #[some (t.owner read),some (.reference (KeyForm.stored x.query)),v]
  let hit := x.table.get x.key
  let key := KeyForm.stored x.key
  ⟨fields x.table none none,x.mem,x.policy,x.bound,hit.isSome,
    fields (result x.table x.key) (hit.map fun _ => key) (hit.map fun n => read ⟨x.key,n⟩),
    if hit.isSome && !pair then release key x.mem else x.mem⟩

private def pattern (pair s : Bool) : Pattern Mark Part :=
  let fields := fun done =>
    let k := if done then .object (.atom .key) else .vacant
    let v := if done then Symbol.object (.atom .value) else .vacant
    if pair then #[map done,keyRef,k,v] else #[map done,keyRef,v]
  ⟨fields false,s,fields s,if s && !pair then 1 else 0⟩

def paths [QueryKey.Reader K] [Home.Select K] [DecidableEq Instr] (pair : Bool) (p : Checked) :
    Family (spec (K:=K) pair) Bool Mark Part p where
  all := [true,false]
  covers := by intro b; cases b <;> decide
  input := fun b => Sample b K
  request _ x := x.toRequest
  complete x := ⟨_,Sample.of x,rfl⟩
  world _ := env
  pattern := pattern pair
  meaning s x := by
    simp only [spec,←physical x,x.lookup]
    cases pair <;> cases s <;> rfl
  reader := reader p

end Vive.Core.Reference.Library.WordMap.Remove
