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

open Views.Program (Next)
open Views (Worker Frame Status)

def Kernel.resolve (k : Kernel) : Views.Program.Resolver := fun name =>
  (k.find? name).map (fun f => ⟨f.worker,none⟩)

private def Kernel.prelude (k : Kernel) (fast : Bool) (w : Worker) (f : Frame) : Option Frame :=
  if fast then
    match (k.find? w.name).bind Function.fast with
    | some rule => if rule.label == f.label then rule.run w.vars f else some f
    | none => some f
  else some f

def Kernel.loop (k : Kernel) (fast : Bool) (host : ByteIO.Host) : Nat → Next → Status
  | _,.stop ok slots m => .returned ok slots m
  | _,.undefined => .undefined
  | 0,.go _ f _ | 0,.inside _ f .. | 0,.painting _ f .. | 0,.writing _ f .. => .running f
  | n+1,.go w f stack => match k.prelude fast w f with
    | some staged => k.loop fast host n (Views.Program.advance k.resolve w staged stack host)
    | none => .undefined
  | n+1,.inside w f c stack => k.loop fast host n (Views.Program.inside w f c stack host)
  | n+1,.painting w f c stack => k.loop fast host n (Views.Program.paint w f c stack)
  | n+1,.writing w f p lo dst stack => k.loop fast host n (Views.Program.last w f p lo dst stack)

theorem Kernel.baseline (k : Kernel) (host : ByteIO.Host) (n : Nat) (at_ : Next) :
    k.loop false host n at_ = Views.Program.runFrom k.resolve host n at_ := by
  induction n generalizing at_ with
  | zero => cases at_ <;> rfl
  | succ n ih => cases at_ <;> first | rfl | exact ih _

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
  let w := (← k.find? k.entry).worker
  guard (q.accepts w)
  let .returned ok slots heap := k.loop fast host budget (.go w (Views.initial w q.args q.heap) []) | none
  guard (heap.map ByteArray.data == q.heap.map ByteArray.data)
  return ⟨ok,Views.readWord slots (w.params.length-1)⟩

/-- A search allowance in labels. Only completed executions supply results. -/
def Kernel.allowance (k : Kernel) (q : Query) : Nat :=
  (q.data.size+2) * (k.functions.map (·.worker.blocks.length)).sum

def Kernel.invoke (k : Kernel) (q : Query) : Option Reply := do
  let plain ← k.apply q false (k.allowance q)
  let fast ← k.apply q true (k.allowance q)
  if plain = fast then some plain else none

theorem Kernel.profiles {k : Kernel} (got : k.invoke q = some r) (fast : Bool) : k.apply q fast (k.allowance q) = some r := by
  obtain ⟨_,base,part⟩ := Option.bind_eq_some.mp got
  obtain ⟨_,opt,seen⟩ := Option.bind_eq_some.mp part
  split at seen <;> try contradiction
  rename_i eq
  cases eq
  cases Option.some.inj seen
  cases fast <;> assumption

end Vive.C.Views.Search
