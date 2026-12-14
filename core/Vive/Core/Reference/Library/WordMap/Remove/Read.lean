-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Reader
import Vive.Core.Reference.Library.Adapter.Cases

/-! Pair removal transfers the resident key and value. Value-only
    removal releases the stored key and keeps the borrowed query. -/
namespace Vive.Core.Reference.Library.WordMap.Remove
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

def spec (pair words : Bool) (x : Borrow.Request K) : Call :=
  let read := x.contents words
  let fields := fun (t : Table K) k v => if pair then #[some (t.owner read),some (.reference (KeyForm.stored x.query)),k,v]
    else #[some (t.owner read),some (.reference (KeyForm.stored x.query)),v]
  let hit := x.table.get x.key
  let key := KeyForm.stored x.key
  ⟨fields x.table none none,x.mem,x.policy,x.bound,hit.isSome,
    fields (result x.table x.key) (hit.map fun _ => key) (hit.map fun n => read ⟨x.key,n⟩),
    if hit.isSome && !pair then release key x.mem else x.mem⟩

private def pattern (pair words s : Bool) : Pattern Mark Part :=
  let fields := fun done =>
    let k := if done then .object (.atom .key) else .vacant
    let v := if done then (payload words).symbol else .vacant
    if pair then #[map done,keyRef,k,v] else #[map done,keyRef,v]
  ⟨fields false,s,fields s,if s && !pair then 1 else 0⟩

def paths [QueryKey.Reader K] [Home.Select K] [DecidableEq Instr] (pair words : Bool) (p : Checked) :
    Family (spec (K:=K) pair words) Bool Mark Part p where
  all := [true,false]
  covers := by intro b; cases b <;> decide
  input := fun b => Sample b K
  request _ x := x.toRequest
  complete x := ⟨_,Sample.of x,rfl⟩
  world _ := env words
  pattern := pattern pair words
  meaning s x := by
    simp only [spec,←physical (words:=words) x,x.lookup]
    cases pair <;> cases words <;> cases s <;> rfl
  reader := reader p words

def certify? [QueryKey.Reader K] [Home.Select K] [DecidableEq Instr] (pair words : Bool) (p : Checked) (q : CheckedProc) :=
  (paths (K:=K) pair words p).certify? q
end Vive.Core.Reference.Library.WordMap.Remove
