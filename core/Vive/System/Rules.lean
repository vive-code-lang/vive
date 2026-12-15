-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word
import Vive.Language.Program
import Vive.System.SlotKind
import Vive.SystemViewCheck

/-! Slot kinds at the two exits of an operation on the system heap. -/

namespace Vive.System

abbrev Ctx := List Kind
abbrev Cut := Nat

export Vive.Core.IR (Arg Cmp)

abbrev Bin := Vive.Core.IR.Bin

def _root_.Vive.Core.IR.Arg.typed (t : Ctx) : Arg → Bool
  | .lit _ => true
  | .reg i => t[i]? == some .word

def writable (t : Ctx) (i : Nat) := t[i]?.any (· != .owner)

inductive VariantOp where
  | inject (dst : Nat) (arms : List Nat) (tag : UInt64) (fields : List Nat)
  | openArm (src tag : Nat) (fields : List Nat)
  | copy (src dst : Nat)
  | clear (slots : List Nat)
  deriving Repr

def replaceKinds : List (Nat × Kind) → Ctx → Option Ctx
  | [],t => some t
  | (i,k)::rest,t => if writable t i && k != .owner then replaceKinds rest (t.set i k) else none

def VariantOp.check (t : Ctx) : VariantOp → Option (Option Ctx × Option Ctx)
  | .inject d arms tag ids => do
    guard (arms[tag.toNat]? == some ids.length && ids.all (fun i => t[i]? == some .word))
    let u ← replaceKinds (ids.map (·,.vacant) ++ [(d,.variant arms)]) t
    return (some u,none)
  | .openArm src tag ids => do
    let some (.variant arms) := t[src]? | none
    guard (arms[tag]? == some ids.length)
    let u ← replaceKinds ((src,.vacant)::ids.map (·,.word)) t
    return (some u,some t)
  | .copy i d => do
    let k ← t[i]?
    guard (k != .vacant)
    let u ← replaceKinds [(d,k)] t
    return (some u,none)
  | .clear ids => do
    let u ← replaceKinds (ids.map (·,.vacant)) t
    return (some u,none)

inductive Op where
  | variant (v : VariantOp)
  | set (dst : Nat) (value : Arg)
  | ctz (dst : Nat) (value : Arg)
  | bin (fn : Bin) (dst : Nat) (a b : Arg)
  | test (cmp : Cmp) (a b : Arg)
  | allocate (dst : Nat) (length : Arg)
  | grow (slot : Nat) (length : Arg)
  | load (dst slot : Nat) (index : Arg)
  | store (slot : Nat) (index value : Arg)
  | copy (dst : Nat) (offset : Arg) (src : Nat) (start count : Arg)
  | move (src dst : Nat)
  | release (slot : Nat)
  | clear (slot : Nat)
  | cleanup
  | save (slot : Nat) (value : Arg)
  | restore (dst slot : Nat)
  | views (slot : Nat) (body : Memory.Program)
  deriving Repr

def present (t : Ctx) (i : Nat) := t[i]?.isSome

def checkOp (op : Op) (t : Ctx) : Option (Option Ctx × Option Ctx) :=
  let yes (s : Ctx) := (some s, none)
  let both (s : Ctx) := (some s, some t)
  match op with
  | .variant v => v.check t
  | .set d a => if writable t d && a.typed t then some (yes (t.set d .word)) else none
  | .ctz d a => if writable t d && a.typed t then some (yes (t.set d .word)) else none
  | .bin _ d a b => if writable t d && a.typed t && b.typed t then some (yes (t.set d .word)) else none
  | .test _ a b => if a.typed t && b.typed t then some (both t) else none
  | .allocate d n => if t[d]? == some .vacant && n.typed t then some (both (t.set d .owner)) else none
  | .grow s n => if t[s]? == some .owner && n.typed t then some (both t) else none
  | .load d s i => if writable t d && t[s]? == some .owner && i.typed t then some (both (t.set d .word)) else none
  | .store s i a => if t[s]? == some .owner && i.typed t && a.typed t then some (both t) else none
  | .copy d offset s start count =>
    if t[d]? == some .owner && t[s]? == some .owner && offset.typed t && start.typed t && count.typed t
      then some (both t) else none
  | .move s d => do
    let k ← t[s]?
    if k != .vacant && t[d]? == some .vacant then some (yes ((t.set s .vacant).set d k)) else none
  | .release s => if t[s]? == some .owner then some (yes (t.set s .vacant)) else none
  | .clear s => if writable t s then some (yes (t.set s .vacant)) else none
  | .cleanup => some (yes (t.map fun _ => .vacant))
  | .save s a => if present t s && a.typed t then some (yes t) else none
  | .restore d s => if writable t d && present t s then some (both (t.set d .word)) else none
  | .views s p => if t[s]? == some .owner && viewStructuralOK p then some (both t) else none

def divide (n : Nat) (xs : List α) : Option (List α × List α) :=
  if n ≤ xs.length then some (xs.take n, xs.drop n) else none

def rules : Language.Rules Ctx Op Cut where
  prim := checkOp
  split := divide
  join _ a b := some (a ++ b)
  fits := (· == ·)

end Vive.System
