-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Model
import Vive.Core.Optimize.ReturnBounds
import Vive.Core.Check.CallAccess

namespace Vive.Core

/-- On success, two returned byte windows cover disjoint parts of one input. -/
structure LoanSplit where
  parent : Nat
  left : Nat
  right : Nat
  deriving BEq, Repr, Inhabited

namespace LoanSplit

/-- Only the last writeback supplies an actual. Window formals restore
    their original parent descriptor on both exits. -/
def output? (args : List Nat) (ws : List CallWindow) (i : Nat) : Option Nat :=
  if ws.any (·.position == i) then none else ReturnBounds.actual? args i

def actual? (s : LoanSplit) (args : List Nat) (ws : List CallWindow) : Option LoanSplit := do
  return ⟨← args[s.parent]?, ← output? args ws s.left, ← output? args ws s.right⟩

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

def next (s : LoanSplit) (issues : Op → Bool) (code : Array Instr)
    (node : Nat × Phase) : Except String (List (Nat × Phase)) :=
  match code[node.1]? with
  | some (.step op yes no) => .ok [(yes, s.step issues node.2 op true), (no, s.step issues node.2 op false)]
  | some (.jump j) => .ok [(j,node.2)]
  | some (.ret true) => if node.2 = .issued then .ok [] else .error ""
  | _ => .ok []

def checked (s : LoanSplit) (issues : Op → Bool) (p : CheckedProc) : Bool :=
  p.decl.nativeLeaf.isNone && !p.decl.isMethod && !p.code.isEmpty &&
    (Analysis.Reachable.reachableFromRoots [(0, Phase.input)] (s.next issues p.code)).isOk

def opens (parent dst : Nat) : Op → Bool
  | .openWindow w => w.source == parent && w.dst == dst
  | _ => false

def lent (q : CheckedProc) (xs : List Nat) (ws : List CallWindow) (i result : Nat) : Bool :=
  let j := xs.idxOf result
  output? xs ws j == some result &&
    (LoanSplit.mk i j j).checked (opens i j) q

def windows (s : LoanSplit) (q : CheckedProc) (xs : List Nat) (a b : CallWindow) : Bool :=
  let l := a.position
  let r := b.position
  let ws := [a,b]
  l != r && xs[l]? == some s.parent && xs[r]? == some s.parent &&
    windowsApart (some a) (some b) &&
    ((lent q xs ws l s.left && lent q xs ws r s.right) ||
     (lent q xs ws r s.left && lent q xs ws l s.right))

def issues (s : LoanSplit) (lookup : String → Option CheckedProc) : Op → Bool
  | .call n [] xs [a,b] => (lookup n).any (s.windows · xs a b)
  | _ => false

private def candidate (d : Proc) : Option LoanSplit := do
  guard (d.args.any fun slot => !slot.live && slot.ty.isByteView)
  let returned := d.exitNames true
  let [l,r] := d.args.zipIdx.filter fun (slot,_) => !slot.live && slot.ty.isByteView && returned.contains slot.name
    | none
  let src ← l.1.exactRoot?
  guard (r.1.exactRoot? == some src)
  let parent ← d.args.findIdx? (fun slot => slot.live && slot.name == src && slot.ty.isByteView)
  return ⟨parent,l.2,r.2⟩

def infer (lookup : String → Option CheckedProc) (p : CheckedProc) : Option LoanSplit := do
  let s ← candidate p.decl
  guard (s.checked (s.issues lookup) p)
  return s

end LoanSplit
end Vive.Core
