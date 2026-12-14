-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Ascii.Proof
import Vive.Core.Reference.Library.PackedKey.Load
import Vive.Core.Reference.Library.Adapter.Contract
import Vive.Core.Reference.Library.Adapter.Forward

namespace Vive.Core.Reference.Library.PackedKey.Ascii
open Adapter

def width : Phase → Nat
  | .group | .one true | .marked true _ => 4
  | .one false | .marked false _ => 1
  | _ => 0

private theorem active (r : Given s) (more : n<width s.out) : r.val.i+n<r.val.x.k.data.cells.size := by
  let c := r.val
  have eq (w) : width (cell c w)=if w then 4 else 1 := by unfold cell;cases w<;>split<;>rfl
  rw [pick r] at more
  change n<width (route c) at more
  unfold route at more
  by_cases op : c.begin_
  · simp [op,width] at more
  have ok := (c.go (by cases h : c.begin_ <;>simp_all)).1
  apply c.x.present ok
  change c.i+n<c.x.end_
  rw [if_neg op] at more
  by_cases lt : c.i<c.x.end_
  · rw [if_pos lt] at more
    by_cases wide : c.i+4≤c.x.end_
    · rw [if_pos wide] at more
      split at more
      · change n<4 at more;omega
      · rw [eq] at more;change n<4 at more;omega
    · rw [if_neg wide,eq] at more;change n<1 at more;omega
  · simp [lt,width] at more

private def load (s : tree.Leaf) (f : Template F Part) (m j d : Nat) arg :
    Option (Adapter.Effect (world s) (.load j d arg) f m) := do
  if src : f.object? d=some (.ref (.atom ())) then
    for n in (List.range (width s.out)).attach do
      if pos : f.number? arg=some (.ref (step n.val)) then
        return ⟨true,f.set! j (num (packet n.val)),m,fun r =>
          loadPacket (world s r) r.val.x.k.data src rfl pos (advance r.val _) (active r (List.mem_range.mp n.property)) rfl⟩
  none

private def frame_ (v : Slot) := #[num hi,v]
variable [DecidableEq Instr]
private def worker (p : Checked) (s : tree.Leaf) : Summarize (world s) p := fun q f m => do
  if h : f=frame_ .vacant then
    let c ← body? q Extent.code 3
    return ⟨true,frame_ (num end_),m,⟨5,0⟩,false,fun r => by
      let x := r.val.x
      have run := Extent.rounded (p:=p) (pol:=x.policy) (m:=x.mem) c.down x.hi x.limit.toNat_lt
      unfold Extent.args at run
      rw [show x.hi.toUInt64=x.limit from UInt64.ofNat_toNat] at run
      unfold entry;rw [h]
      exact run,by intro no;contradiction⟩
  none

private def reader (p : Checked) (s : tree.Leaf) : Reader (world s) p :=
  let v := Formula.reader p env tree s
  {v with
   primitive:=fun op f m => match op with
    | .load j d arg => load s f m j d arg
    | .countZeros side j arg => v.primitive (.countZeros side j arg) f m
    | other => structured? (fun (r : Given s) => symbols r.val) other f m
   worker:=worker p s}
def paths (p : Checked) : Flow.Flexible scheme p where
  all := tree.leaves.attach
  covers := by intro k;simp
  reader := reader p
  sound := sound

private def result (h : VacantLocals q 25) (c : Flow.Proof scheme.invariant p q) :
    Implementation Input.spec p q where
  cost := ⟨c.rate*2,c.rate⟩
  executes x := by
    have run := c.runs (node (first x))
    unfold Flow.Invariant.run at run
    rw [state] at run
    change Returns p x.policy (c.rate*2+c.rate*x.spec.units) (Machine.frame q (x.args none))
      x.mem x.spec.ok x.spec.out x.mem
    rw [Machine.frame,entry_vacant_locals h,show c.rate*2+c.rate*x.spec.units=c.rate*(x.spec.units+2) by rw [Nat.mul_add,Nat.add_comm]]
    exact run

def certify? (p : Checked) (q : CheckedProc) :=
  if h : VacantLocals q 25 then ((paths p).certify? q).map (result h) else none
def rule := Raw.rule "Vive.Core.Reference.Library.PackedKey.Ascii.Input.spec"
  "A packed key with exactly ceil(byte count / 8) words"
  "Returns the first non-ASCII byte index in the interval, or the limit if all its bytes are ASCII"
  "Refuses a reversed or out-of-range interval" "Preserves the key and memory"
  "ceil(limit / 8) minus floor(start / 8), clamped at zero" Input.spec
  (Forward.read? 4 (fun _ => ⟨rfl,rfl⟩) certify?)
end Vive.Core.Reference.Library.PackedKey.Ascii
