-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Append.Model
import Vive.Core.Reference.Library.BytePool.Index.Model
import Vive.Core.Reference.Library.WordMap.Write.Growth.Reserve

namespace Vive.Core.Reference.Library.BytePool.Index
open WordMap
instance : QueryKey Spelling := ⟨Table.Valid,id,fun _ k=>k,fun _ _ _=>rfl,Table.depth⟩

def fields (y : Pair) := [Value.word y.value]
def packed (t : Table Spelling) := Value.record [t.backing fields,.word (mask t.width)]
theorem Request.encoded (x : Request) : packed x.t=x.probe.owner := rfl

namespace Intern
structure Input extends Request where
  backed : pool.valid
  count : t.len=pool.entries.size
  value : Value

private theorem regions [KeyForm K] [DecidableEq K] (t : Table K) :
    (Rehash.attempt t n pol m).mem.regions=m.regions := by
  cases n
  · rfl
  · unfold Rehash.attempt Rehash.resize Reference.request
    dsimp only
    repeat' split
    all_goals rfl

namespace Input
variable (x : Input)
def id_ := x.t.len.toUInt64
def write : Write.Request Spelling where
  table:=x.t
  invariant:=x.valid
  read:=wordValue
  query:=x.toRequest.key
  policy:=x.r.policy
  mem:=x.r.mem
  value:=x.id_
def append : BytePool.Append.Input where
  r:=x.r
  pool:=x.pool
  valid:=x.backed
  mem:=x.write.allocation.mem
  regions:=regions x.t
  hash:=x.toRequest.key.raw
  value:=x.value

def found := x.write.found
def placed := x.write.inserted
def published := x.placed && x.append.ok
def ok := x.found || x.published
def table := if x.published then x.write.written else x.write.next
def rows := if x.placed then x.append.result else x.pool
def memory := if x.placed then x.append.reserve.memory else x.write.allocation.mem
def ordinal := if x.found then x.write.old else x.id_
def spare : Value := if x.found then .record [.word 1,x.value] else .record [.word 0]
def work (cached : Bool) := x.write.units+x.r.len+if cached then 0 else Digest.count x.r

def slots (cached : Bool) (t : Table Spelling) (s : Pool) (initial id spare : Option Value) :=
  let index := some (packed t)
  if cached then #[index,some s.record,Bytes.view x.r.view,word x.toRequest.key.raw,initial,id,spare]
  else #[index,some s.record,Bytes.view x.r.view,initial,id,spare]

def spec (cached : Bool) : Adapter.Call :=
  let out := if x.ok then x.slots cached x.table x.rows none (word x.ordinal) (some x.spare)
    else x.slots cached x.table x.rows (some x.value) none none
  ⟨x.slots cached x.t x.pool (some x.value) none none,x.r.mem,x.r.policy,x.work cached,x.ok,out,x.memory⟩

theorem ord : x.id_.toNat=x.pool.entries.size := by
  unfold id_;rw [x.count,UInt64.toNat_ofNat_of_lt' (Pool.lengths x.backed).1]
theorem installed (yes : x.published) : x.write.allocation.ok ∧ x.found=false ∧ x.append.ok := by
  simpa [published,placed,Write.Request.inserted,found,and_assoc] using yes
theorem validTable : x.table.Valid := by
  unfold table;split
  · rename_i yes;exact x.write.prepared.1.add (x.write.accepts (x.installed yes).1)
  · exact x.write.prepared.1
theorem validPool : x.rows.valid := by unfold rows;split <;>first | exact x.append.validResult | exact x.backed
theorem binding (k : Spelling) :
    x.table.get k=if x.published ∧ k=x.toRequest.key then some x.id_ else x.t.get k := by
  unfold table;split
  · rename_i yes
    rw [Write.Request.written,x.write.prepared.1.updated (x.write.accepts (x.installed yes).1),x.write.prepared.2.2]
    simp only [yes,true_and];rfl
  · rename_i no
    simp only [no,Bool.false_eq_true,false_and,↓reduceIte]
    exact x.write.prepared.2.2 k
end Input
end Intern
end Vive.Core.Reference.Library.BytePool.Index
