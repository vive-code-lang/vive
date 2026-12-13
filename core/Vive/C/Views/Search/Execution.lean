-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Search.Parser
import Vive.C.Views.Search.Distance
import Vive.C.Views.Worker.Program

/-!
# Running a parsed byte scanner

The helper uses the byte-view C interpreter, including nested calls,
packed little-endian loads and scalar counters. The optimized profile
additionally executes the parsed memchr prefix at its loop label. A
successful helper query returns the same status and result cell from
both preprocessor choices, with no changes to the byte payload.
-/
namespace Vive.C.Views.Search

open Views (Worker)

structure Query where
  data : Array UInt8
  start : Option UInt64
  needle : UInt64
  old : Option UInt64
  deriving DecidableEq, Repr

def Query.heap (q : Query) : Views.Heap := #[⟨q.data⟩]

def Query.args (q : Query) : Views.Slots :=
  let d : Views.Descriptor := ⟨some ⟨0,0⟩,q.data.size.toUInt64⟩
  ([some (Views.Value.view d)] ++ q.start.toList.map (fun x => some (Views.Value.word x)) ++ [some (Views.Value.word q.needle),q.old.map Views.Value.word]).toArray

def Query.accepts (q : Query) (w : Worker) :=
  w.params.map (·.mode) == ([⟨.bytes false,false⟩] ++ q.start.toList.map (fun _ => ⟨.word,false⟩) ++ [⟨.word,false⟩,⟨.word,true⟩])

structure Reply where
  ok : Bool
  index : Option UInt64
  deriving DecidableEq, Repr

def Kernel.apply (k : Kernel) (q : Query) (fast : Bool) (budget : Nat) (host : ByteIO.Host := Views.Packed.portable) : Option Reply := do
  let workers := k.workers fast
  let find := fun name => workers.find? (·.name == name)
  let w ← find k.entry
  guard (q.accepts w)
  let resolve : Views.Program.Resolver := fun name => (find name).map (fun fn => ⟨fn,none⟩)
  let .returned ok slots heap := Views.Program.execute resolve budget w (Views.initial w q.args q.heap) [] host | none
  guard (heap.map ByteArray.data == q.heap.map ByteArray.data)
  return ⟨ok,Views.readWord slots (w.params.length-1)⟩

/-- A search allowance in labels. Only completed executions supply results. -/
def Kernel.allowance (k : Kernel) (q : Query) : Nat :=
  (q.data.size+2) * (k.functions.map (·.blocks.length)).sum

def Kernel.invoke (k : Kernel) (q : Query) : Option Reply := do
  let plain ← k.apply q false (k.allowance q)
  if k.optimized = none ∨ k.apply q true (k.allowance q) = some plain then some plain else none

theorem Kernel.profiles {k : Kernel} (got : k.invoke q = some r) (fast : Bool) : k.apply q fast (k.allowance q) = some r := by
  obtain ⟨plain,base,part⟩ := Option.bind_eq_some.mp got
  split at part <;> try contradiction
  rename_i ok
  cases Option.some.inj part
  cases fast
  · exact base
  rcases ok with shared | matched
  · simpa only [Kernel.apply,Kernel.workers,shared,Option.getD_none,Bool.false_eq_true,ite_false,ite_true] using base
  · exact matched

end Vive.C.Views.Search
