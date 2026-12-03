-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Iteration.Model

/-! Exact slot contracts for the two internal iteration primitives and
    seven public calls. Each consumer either returns a fresh owner or
    settles the original backing. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Iteration

inductive Operation
  | enter (k : Kind)
  | count (k : Kind)
  | recover
  | release (k : Kind)
  deriving DecidableEq, Repr

def Operation.name : Operation → String
  | .enter .into => "into_iter" | .enter .drain => "drain"
  | .count .into => "into_len" | .count .drain => "drain_len"
  | .recover => "drain_finish_empty"
  | .release .into => "release_into" | .release .drain => "release_drain"

def Operation.all : List Operation :=
  [.enter .into,.enter .drain,.count .into,.count .drain,.recover,.release .into,.release .drain]

def carrier (k : Kind) := Ty.named (if k = .into then "HashMapIntoIter" else "HashMapDrain") [.word,.word]

def signature (q : Operation) (proc : CheckedProc) : Bool :=
  let fields := proc.decl.args.map (fun s => (s.ty,s.live))
  let box := fun t => match fields with
    | [(input,true),(.named _ [],false)] => input == t
    | _ => false
  let words := fun ty => fields == [(ty,true),(.word,false),(.word,false)]
  match q with
  | .enter _ => box (.named "HashMap" [.word,.word])
  | .count .drain => words (.ref (carrier .drain))
  | .count .into => words (carrier .into)
  | .recover => box (carrier .drain)
  | .release k => words (carrier k)

def counter (c : Cursor) (k : Kind) :=
  if k = .drain then Value.reference (c.value k) else c.value k

def boxed (ok : Bool) (v : Value) := Value.record [.word (if ok then 0 else 1),v]
def recovery (c : Cursor) := if c.len = 0 then boxed true c.table.owner else boxed false (c.value .drain)

def Operation.args (c : Cursor) : Operation → Slots
  | .enter _ => #[some c.table.owner,none]
  | .count k => #[some (counter c k),none,none]
  | .recover => #[some (c.value .drain),none]
  | .release k => #[some (c.value k),none,none]

def Operation.output (c : Cursor) : Operation → Slots
  | .enter k => #[none,some (boxed true ((Cursor.fromMap c.table).value k))]
  | .count k => #[some (counter c k),word 0,word c.len.toUInt64]
  | .recover => #[none,some (recovery c)]
  | .release _ => #[none,word 0,word 0]

def Operation.final (c : Cursor) (m : Memory) : Operation → Memory
  | .release _ => c.table.disposed m
  | _ => m

def Operation.units (c : Cursor) : Operation → Nat
  | .release _ => c.width-c.pos+c.len
  | _ => 0

inductive Task where
  | public_ (q : Operation)
  | next (k : Kind)
  | finish (k : Kind)

def Task.args (c : Cursor) : Task → Slots
  | .public_ q => q.args c
  | .next k => Iteration.args k c
  | .finish .drain => #[some (c.value .drain),none]
  | .finish .into => #[some (c.value .into)]

def Task.output (c : Cursor) : Task → Slots
  | .public_ q => q.output c
  | .next k => Iteration.output k c
  | .finish .drain => if c.len = 0 then #[none,some c.table.owner] else #[some (c.value .drain),none]
  | .finish .into => if c.len = 0 then #[none] else #[some (c.value .into)]

def Task.ok (nonempty : Bool) : Task → Bool
  | .next _ => nonempty
  | .finish _ => !nonempty
  | .public_ _ => true

def Task.final (c : Cursor) (m : Memory) : Task → Memory
  | .public_ q => q.final c m
  | .finish .into => if c.len = 0 then c.table.disposed m else m
  | _ => m

def Task.units (c : Cursor) : Task → Nat
  | .public_ q => q.units c
  | .next _ => c.skip
  | .finish _ => 0

structure CheckedEffect (p : Checked) (proc : CheckedProc) (task : Task) where
  cost : Adapter.Cost
  runs : ∀ (c : Cursor), c.Ready → ∀ policy m,
    Returns p policy (cost.bound (task.units c)) (Machine.frame proc (task.args c)) m
      (task.ok c.head.isSome) (task.output c) (task.final c m)

end Iteration

end Vive.Core.Reference.Library.WordMap
