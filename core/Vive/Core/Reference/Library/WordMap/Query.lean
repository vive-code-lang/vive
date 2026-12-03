-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Probe
import Vive.Core.Reference.Library.Adapter.Proof

/-! Public word-map observations. A successful Surface Result uses tag 0,
    and a missing key uses tag 1 with the empty payload. -/
namespace Vive.Core.Reference.Library.WordMap

/-- Map operations receive an owner or its borrowed reference, live scalar
    inputs, then fresh scalar outputs. -/
def formals (borrowed : Bool) (inputs outputs : Nat) :=
  let map := Ty.named "HashMap" [.word,.word]
  [(if borrowed then Ty.ref map else map,true)] ++ List.replicate inputs (.word,true) ++ List.replicate outputs (.word,false)

def Shape (proc : CheckedProc) (borrowed : Bool) (inputs outputs : Nat) :=
  proc.decl.args.map (fun s => (s.ty,s.live)) = formals borrowed inputs outputs

instance (proc : CheckedProc) (b : Bool) (i o : Nat) : Decidable (Shape proc b i o) :=
  inferInstanceAs (Decidable (_ = _))

structure KeyRequest where
  table : Table
  valid : table.Valid
  key : UInt64
  policy : RunPolicy
  mem : Memory

inductive Query where
  | len | capacity | isEmpty | get | contains | release
  deriving DecidableEq, Repr

namespace Query

def all := [len,capacity,isEmpty,get,contains,release]

def name : Query → String
  | .len => "len"
  | .capacity => "capacity"
  | .isEmpty => "is_empty"
  | .get => "get"
  | .contains => "contains"
  | .release => "release"

def keyed : Query → Bool | .get | .contains => true | _ => false

def views : Query → Bool | .release | .contains => false | _ => true

def params (q : Query) := formals q.views (if q.keyed then 1 else 0) 2

def signature (q : Query) (proc : CheckedProc) := proc.decl.args.map (fun s => (s.ty,s.live)) = q.params
instance (q : Query) (proc : CheckedProc) : Decidable (q.signature proc) := inferInstanceAs (Decidable (_ = _))

def answer (q : Query) (t : Table) (k : UInt64) : Option UInt64 := match q with
  | .len => some t.len.toUInt64
  | .capacity => some t.capacity.toUInt64
  | .isEmpty => some (if t.len = 0 then 1 else 0)
  | .get => t.get k
  | .contains => some (if (t.get k).isSome then 1 else 0)
  | .release => some 0

def input (q : Query) (t : Table) : Value := if q.views then .reference t.owner else t.owner

def args (q : Query) (t : Table) (k : UInt64) : Slots :=
  let map := some (q.input t)
  if q.keyed then #[map,word k,none,none] else #[map,none,none]

def result (q : Query) (t : Table) (k : UInt64) : Slots :=
  let map := if q = .release then none else some (q.input t)
  let answer := q.answer t k
  let tag := word (if answer.isSome then 0 else 1)
  let out := word (answer.getD 0)
  if q.keyed then #[map,word k,tag,out] else #[map,tag,out]

def final (q : Query) (t : Table) (m : Memory) : Memory :=
  if q = .release then t.disposed m else m

end Query

structure Read (p : Checked) (proc : CheckedProc) (q : Query) where
  signature : q.signature proc
  cost : Adapter.Cost
  executes : ∀ (t : Table), t.Valid → ∀ k policy m,
    Returns p policy (cost.bound (t.depth k)) (Machine.frame proc (q.args t k)) m true
      (q.result t k) (q.final t m)

end Vive.Core.Reference.Library.WordMap
