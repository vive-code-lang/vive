-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Measure.Reader
import Vive.Core.Reference.Library.Collection.Joining.Frame

/-! Both clone cursors share
    the length-and-reserve preflight. Their selected bodies
    place the separator width and destination in different slots. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining

namespace Opening
inductive Mode where | concat | join deriving DecidableEq
namespace Mode
def paired : Mode → Bool | .concat => false | _ => true
def setup : Mode → Op | .concat => .set 6 (.lit 0) | .join => .len 6 1
def size : Mode → Nat | .join => 7 | _ => 3
def dest : Mode → Nat | .join => 5 | _ => 2
def count : Mode → Nat | .concat => 5 | .join => 9
def no : Mode → Nat | .concat => 7 | .join => 11
def tail : Mode → List Instr
  | .concat => [.step (.set 4 (.lit 0)) 4 4,.step (.set 5 (.lit 0)) 5 5,.step (.pack 1 [2,4,5,3]) 6 6,.ret true,.ret false]
  | .join => [.step (.set 8 (.lit 0)) 4 4,.step (.set 9 (.lit 0)) 5 5,
    .step (.set 10 (.lit 0)) 6 6,.step (.set 11 (.lit 0)) 7 7,.step (.pack 3 [8,9]) 8 8,
    .step (.pack 4 [10]) 9 9,.step (.pack 2 [3,4,5,7,11]) 10 10,.ret true,.ret false]
variable (k : Mode)
def call := [0,6,k.size]
def code (name : String) :=
  [.step k.setup 1 1,.step (.call name [] k.call []) 2 k.no,.step (.init k.dest (.reg k.size)) 3 k.no]++k.tail
def slots (r : Request) (gap n dst : Option Value) :=
  let a := some r.rows.value
  let b := some (Store.slice r.sep)
  match k with
  | .concat => #[a,none,dst,n,none,none,gap]
  | .join => #[a,b,none,none,none,dst,gap,n,none,none,none,none]
variable (r : Request)
def origin := r.measures k.paired
def ok := r.ok k.paired
def valid := r.total k.paired<2^64
instance : Decidable (k.valid r) := inferInstanceAs (Decidable (_<_))
def init := k.slots r none none none
def work := k.slots r (word (k.origin r).gap)
def start := k.work r none none
def granted := k.work r (val (r.total k.paired)) none
def started := k.work r (val (r.total k.paired)) (r.vector k.paired [])
def ready := k.work r (k.origin r).out none
def input := r.args k.paired none
def output (v : Value) := r.args k.paired (if k.ok r then some v else none)
end Mode
structure Reader (p : Checked) (q : CheckedProc) (k : Mode) where
  w : Measure.Worker p
  body : Body q (k.code w.name) k.count
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) (k : Mode) : Option (Reader p q k) := do
  let w ← Library.Worker.find? p q 1 (Measure.read? p)
  let body ← body? q (k.code w.name) k.count
  return ⟨w,body.down⟩
end Opening
end Joining

end Vive.Core.Reference.Library.Collection
