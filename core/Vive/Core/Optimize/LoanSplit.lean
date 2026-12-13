-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ExitMasks
import Vive.Core.CallFrame.Model
import Vive.Core.Optimize.CallSummary
import Vive.Core.Check.CallAccess

namespace Vive.Core.LoanSplit

inductive Phase where
  | input | issued | lost
  deriving DecidableEq, Hashable

/-- Follow one input up to issuance, then the returned views. An unknown
    replacement ends the proof on that path, including a failed call. -/
def step (s : LoanSplit) (issues : Op → Bool) (phase : Phase) (op : Op) (ok : Bool) : Phase :=
  match phase with
  | .input =>
    if ok && issues op then .issued
    else if CallFrame.keeps {} s.parent ok op then .input else .lost
  | .issued =>
    if CallFrame.keeps {} s.left ok op && CallFrame.keeps {} s.right ok op then .issued else .lost
  | .lost => .lost

/-- Scheduled protocols can choose either continuation. Ordinary
    operations only refuse on a feasible negative edge. -/
def negative (op : Op) := op.canTakeFailure || (op matches .protocol _)

def next (s : LoanSplit) (issues : Op → Bool) (code : Array Instr)
    (node : Nat × Phase) : Except String (List (Nat × Phase)) :=
  match code[node.1]? with
  | some (.step op yes no) => .ok ((yes, s.step issues node.2 op true) ::
      if negative op then [(no, s.step issues node.2 op false)] else [])
  | some (.jump j) => .ok [(j,node.2)]
  | some (.ret true) => if node.2 = .issued then .ok [] else .error ""
  | _ => .ok []

def checked (s : LoanSplit) (issues : Op → Bool) (p : CheckedProc) : Bool :=
  p.decl.nativeLeaf.isNone && !p.decl.isMethod && !p.code.isEmpty &&
    (Analysis.Reachable.reachableFromRoots [(0, Phase.input)] (s.next issues p.code)).isOk

def opens (parent dst : Nat) : Op → Bool
  | .object (.reborrow d a) => a == parent && d == dst
  | .openWindow w => w.source == parent && w.dst == dst
  | .object (.view d a (.lit k) _ ⟨_,.same⟩) => k == 0 && a == parent && d == dst
  | _ => false

def lent (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) (i result : Nat) : Bool :=
  let j := xs.idxOf result
  output? xs ws j == some result &&
    (LoanSplit.mk i j j).checked (opens i j) q

def windows (s : LoanSplit) (q : CheckedProc) (xs : List Nat) (a b : CallWindow) (width : Nat) : Bool :=
  let l := a.position
  let r := b.position
  let ws := [a,b]
  a.stride == width && b.stride == width && l != r && xs[l]? == some s.parent && xs[r]? == some s.parent &&
    windowsApart (some a) (some b) &&
    ((lent q xs ws l s.left && lent q xs ws r s.right) ||
     (lent q xs ws r s.left && lent q xs ws l s.right))

def issues (s : LoanSplit) (lookup : String → Option CheckedProc) (width : Nat) : Op → Bool
  | .call n [] xs [a,b] => (lookup n).any (s.windows · xs a b width)
  | _ => false

@[inline] def candidate (d : Proc) (view : Ty → Bool) : Option LoanSplit := do
  guard (d.args.any fun slot => !slot.live && view slot.ty)
  let results := d.withExitMask true d.args.length fun returned =>
    Analysis.Indexed.filterMap d.args fun i slot =>
      if !slot.live && view slot.ty && returned slot.name then some (slot,i) else none
  let [l,r] := results | none
  let src ← l.1.exactRoot?
  guard (r.1.exactRoot? == some src)
  let parent ← d.args.findIdx? (fun slot => slot.live && slot.name == src && view slot.ty)
  return ⟨parent,l.2,r.2⟩

def infer (lookup : String → Option CheckedProc) (p : CheckedProc) : Option LoanSplit := do
  let s ← candidate p.decl Ty.isByteView
  guard (s.checked (s.issues lookup 1) p)
  return s

end Vive.Core.LoanSplit
