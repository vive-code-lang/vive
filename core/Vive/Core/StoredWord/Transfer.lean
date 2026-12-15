-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StoredWord.Frame.Model
import Vive.Core.StoredWord.Scalar
import Vive.Core.IR.Comparison
import Vive.Core.WrittenSlots

/-! Transfer an unsigned upper bound from one frame to the next, using the
    changed slots and the result learned on the chosen edge. -/
namespace Vive.Core.StoredWord

def entry (p : CheckedProc) : Frame := .unknown p.decl.slotCount

def Frame.upper (row : Frame) : Arg → Nat
  | .lit k => k.toNat
  | .reg i => decode ((row.get? i).getD 0)

def binBound (facts : Frame) (fn : Bin) (a b : Arg) : Nat :=
  let literal := fun | .lit k => some k | .reg _ => none
  binaryUpper fn (literal a) (literal b) (Frame.upper facts a) (Frame.upper facts b)

/-- Compute the changed word once. Unlisted words keep their bounds exactly
    when the instruction's write summary says they survive that edge. -/
def learned (facts : Frame) (op : Op) (ok : Bool) : Option (Nat × Nat) :=
  match op with
  | .cmp cmp (.lit k) (.reg j) => some (j,min (Frame.upper facts (.reg j)) ((cmp.edge ok).flip.upperBound k.toNat))
  | .cmp cmp (.reg j) (.lit k) => some (j,min (Frame.upper facts (.reg j)) ((cmp.edge ok).upperBound k.toNat))
  | .cmp cmp (.reg i) (.reg j) =>
    let rel := cmp.edge ok
    let x := Frame.upper facts (.reg i)
    let y := Frame.upper facts (.reg j)
    if rel.impliesLE && y < x then some (i,y)
    else if rel.flip.impliesLE && x < y then some (j,x)
    else none
  | .set d a => some (d,Frame.upper facts a)
  | .countZeros _ d _ => some (d,64)
  | .bin fn d a b => some (d,binBound facts fn a b)
  | .divmod q r a (.lit k) =>
    if ok && q != r then some (q,Frame.upper facts a / k.toNat) else none
  | .select cmp d x y yes no =>
    let a := Frame.upper facts yes
    let b := Frame.upper facts no
    some (d, if selectsMin cmp x y yes no then min a b else max a b)
  | .scalar d (.boolSet b) => some (d,if b then 1 else 0)
  | .scalar d (.boolXor ..) => some (d,1)
  | .scalar d (.integer op _ _) =>
    if op.transfersToWord ok then some (d,op.src.upper.toNat)
    else if op.fn.compares && op.dst == .word then some (d,1)
    else none
  | .byteLoad d _ _ layout => if ok then some (d,layout.maxValue.toNat) else none
  | .scalar d (.bits .binary32 _) => if ok then some (d,0xffffffff) else none
  | _ => none

def forget (facts : Frame) : List Nat → Frame
  | [] => facts
  | i :: rest => forget (facts.put i 0) rest

def transfer (facts : Frame) (op : Op) (ok : Bool) : Frame :=
  let bound := learned facts op ok
  let kept := match Range.writtenSlots ok op with
    | some slots => forget facts (if let some (dst,_) := bound then slots.erase dst else slots)
    | none => .unknown facts.size
  match bound with
  | some (dst,cap) => kept.put dst (encode cap)
  | none => kept

/-- Propagate caller-provided bounds through successful operations to the returned word. -/
def resultBound (facts : Frame) (ops : List Op) : Nat :=
  Frame.upper (ops.foldl (fun bounds op => transfer bounds op true) facts) (.reg 0)

end Vive.Core.StoredWord
