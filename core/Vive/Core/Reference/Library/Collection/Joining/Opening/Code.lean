-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Measure.Reader
import Vive.Core.Reference.Library.Collection.Joining.Frame

/-! Concatenation, joining and direct word joining share
    the length-and-reserve preflight. Their selected bodies
    place the separator width and destination in different slots. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining

namespace Opening
inductive Mode where | concat | join | words deriving DecidableEq
namespace Mode
def paired : Mode → Bool | .concat => false | _ => true
def setup : Mode → Op | .concat => .set 6 (.lit 0) | .join => .len 6 1 | .words => .len 8 1
def gap : Mode → Nat | .words => 8 | _ => 6
def size : Mode → Nat | .join => 7 | _ => 3
def dest : Mode → Nat | .join => 5 | _ => 2
def count : Mode → Nat | .concat => 5 | .join => 9 | .words => 10
def no : Mode → Nat | .concat => 7 | .join => 11 | .words => 37
def wordsBody : List Instr := [
  .step (.cmp .eq (.reg 3) (.lit 0)) 33 4,.step (.len 9 0) 5 5,.step (.bin .sub 10 (.reg 9) (.lit 1)) 6 6,
  .step (.bin .mul 11 (.reg 10) (.reg 8)) 7 7,.step (.cmp .eq (.reg 3) (.reg 11)) 8 21,
  .step (.cmp .eq (.reg 8) (.lit 1)) 9 17,.step (.borrowCell 5 1 (.lit 0)) 10 36,
  .step (.scalar 4 (.project 5 ⟨true,[]⟩)) 11 11,.step (.drop 5) 12 12,
  .step (.cmp .eq (.reg 10) (.lit 0)) 33 13,.step (.set 12 (.reg 4)) 14 14,
  .step (.put 2 12) 15 36,.step (.bin .sub 10 (.reg 10) (.lit 1)) 16 16,.jump 12,
  .step (.cmp .eq (.reg 10) (.lit 0)) 33 18,.step (.appendSlice 2 1) 19 36,.step (.bin .sub 10 (.reg 10) (.lit 1)) 20 20,.jump 17,
  .step (.set 10 (.lit 0)) 22 22,.step (.cmp .lt (.reg 10) (.reg 9)) 23 33,
  .step (.cmp .eq (.reg 10) (.lit 0)) 25 24,.step (.appendSlice 2 1) 25 36,
  .step (.borrowCell 6 0 (.reg 10)) 26 36,.step (.len 11 6) 27 27,.step (.openSlice 7 6 (.lit 0) (.reg 11)) 28 35,
  .step (.appendSlice 2 7) 29 34,.step (.drop 7) 30 30,.step (.drop 6) 31 31,
  .step (.bin .add 10 (.reg 10) (.lit 1)) 32 32,.jump 22,.ret true,.step (.drop 7) 35 35,
  .step (.drop 6) 36 36,.step (.drop 2) 37 37,.ret false]
def tail : Mode → List Instr
  | .concat => [.step (.set 4 (.lit 0)) 4 4,.step (.set 5 (.lit 0)) 5 5,.step (.pack 1 [2,4,5,3]) 6 6,.ret true,.ret false]
  | .join => [.step (.set 8 (.lit 0)) 4 4,.step (.set 9 (.lit 0)) 5 5,
    .step (.set 10 (.lit 0)) 6 6,.step (.set 11 (.lit 0)) 7 7,.step (.pack 3 [8,9]) 8 8,
    .step (.pack 4 [10]) 9 9,.step (.pack 2 [3,4,5,7,11]) 10 10,.ret true,.ret false]
  | .words => wordsBody
variable (k : Mode)
def call := [0,k.gap,k.size]
def code (name : String) :=
  [.step k.setup 1 1,.step (.call name [] k.call []) 2 k.no,.step (.init k.dest (.reg k.size)) 3 k.no]++k.tail
def slots (r : Request) (gap n dst : Option Value) :=
  let a := some r.rows.value
  let b := some (Store.slice r.sep)
  match k with
  | .concat => #[a,none,dst,n,none,none,gap]
  | .join => #[a,b,none,none,none,dst,gap,n,none,none,none,none]
  | .words => #[a,b,dst,n,none,none,none,none,gap,none,none,none,none]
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
