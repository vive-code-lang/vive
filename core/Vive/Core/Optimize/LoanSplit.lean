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
@[inline] def step (s : LoanSplit) (issues : Op → Bool) (phase : Phase) (op : Op) (ok : Bool) : Phase :=
  match phase with
  | .input =>
    if ok && issues op then .issued
    else if CallFrame.keeps {} s.parent ok op then .input else .lost
  | .issued =>
    if CallFrame.keeps {} s.left ok op && CallFrame.keeps {} s.right ok op then .issued else .lost
  | .lost => .lost

@[inline] def next (s : LoanSplit) (issues : Op → Bool) (code : Array Instr)
    (node : Nat × Phase) : Except String (List (Nat × Phase)) :=
  match code[node.1]? with
  | some (.ret true) => if node.2 = .issued then .ok [] else .error ""
  | ins => .ok (CallFrame.outcomes ins node.2 (s.step issues node.2))

def checked (s : LoanSplit) (issues : Op → Bool) (p : CheckedProc) : Bool :=
  p.decl.nativeLeaf.isNone && !p.decl.isMethod && !p.code.isEmpty &&
    (Analysis.Reachable.extendFromRoots [(0, Phase.input)] (s.next issues p.code) {}).isOk

@[inline] def opens (parent dst width : Nat) : Op → Bool
  | .object (.reborrow d a) => a == parent && d == dst
  | .openWindow w => w.source == parent && w.dst == dst && width == 1
  | .object (.view d a _ _ ⟨layout,.same⟩) => a == parent && d == dst && layout.size == width
  | _ => false

def lent (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) (i result width : Nat) : Bool :=
  let j := xs.idxOf result
  output? xs ws j == some result &&
    (LoanSplit.mk i j j).checked (opens i j width) q

def windows (s : LoanSplit) (q : CheckedProc) (xs : List Nat) (a b : CallWindow) (width : Nat) : Bool :=
  let l := a.position
  let r := b.position
  let ws := [a,b]
  a.stride == width && b.stride == width && l != r && xs[l]? == some s.parent && xs[r]? == some s.parent &&
    windowsApart (some a) (some b) &&
    ((lent q xs ws l s.left width && lent q xs ws r s.right width) ||
     (lent q xs ws r s.left width && lent q xs ws l s.right width))

def issues (s : LoanSplit) (lookup : String → Option CheckedProc) (width : Nat) : Op → Bool
  | .call n [] xs [a,b] => (lookup n).any (s.windows · xs a b width)
  | _ => false

@[inline] def outputs (d : Proc) (view : Ty → Bool) : List (Slot × Nat) :=
  if !d.args.any (fun slot => !slot.live && view slot.ty) then [] else
  d.withExitMask true d.args.length fun returned =>
    Analysis.Indexed.filterMap d.args fun i slot =>
      if !slot.live && view slot.ty && returned slot.name then some (slot,i) else none

@[inline] def parent? (d : Proc) (view : Ty → Bool) (l r : Slot) : Option Nat := do
  let src ← l.exactRoot?
  guard (r.exactRoot? == some src)
  d.args.findIdx? (fun slot => slot.live && slot.name == src && view slot.ty)

@[inline] def candidate (d : Proc) (view : Ty → Bool) : Option LoanSplit := do
  let [l,r] := outputs d view | none
  return ⟨← parent? d view l.1 r.1,l.2,r.2⟩

def infer (lookup : String → Option CheckedProc) (p : CheckedProc) : Option LoanSplit := do
  let s ← candidate p.decl Ty.isByteView
  guard (s.checked (s.issues lookup 1) p)
  return s

end Vive.Core.LoanSplit
