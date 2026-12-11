-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! The scheduler language pairs each instruction with its input type.
The erased program carries only the instructions and their destinations. -/

namespace Vive.Language

@[inline] def pick (v : α × α) (b : Bool) : α := if b then v.1 else v.2

inductive Instr (Op Cut : Type) where
  | step (op : Op) (yes no : Nat)
  | jump (target : Nat)
  | branch (yes no : Nat)
  | ret (success : Bool)
  | call (cut : Cut) (callee yes no : Nat)
  | tail (callee : Nat)
  | fork (cut : Cut) (leftProc rightProc yes no : Nat)
  deriving Repr

instance [Inhabited Op] : Inhabited (Instr Op Cut) := ⟨.step default 0 0⟩

/-- Local destinations in success then refusal order. Tail transfers and
    returns leave the current procedure. -/
def Instr.destinations : Instr Op Cut → List Nat
  | .step _ yes no | .branch yes no | .call _ _ yes no | .fork _ _ _ yes no => [yes, no]
  | .jump dst => [dst]
  | .ret _ | .tail _ => []

def Instr.retarget (target : Nat → Nat) : Instr Op Cut → Instr Op Cut
  | .step op yes no => .step op (target yes) (target no)
  | .jump dst => .jump (target dst)
  | .branch yes no => .branch (target yes) (target no)
  | .call cut id yes no => .call cut id (target yes) (target no)
  | .fork cut l r yes no => .fork cut l r (target yes) (target no)
  | instr => instr

@[match_pattern, inline] abbrev Instr.prim (op : Op) (yes no : Nat) : Instr Op Cut :=
  .step op yes no

structure Proc (T Op Cut : Type) where
  entry : T
  exits : T × T
  blocks : List (T × Instr Op Cut)
  deriving Repr

abbrev Program (T Op Cut : Type) := List (Proc T Op Cut)

structure Rules (T Op Cut : Type) where
  prim : Op → T → Option (Option T × Option T)
  split : Cut → T → Option (T × T)
  join : Cut → T → T → Option T
  fits : T → T → Bool

/-- The operation can take either exit and retains the same state on both. -/
def unchanged (t : T) : Option (Option T × Option T) := some (some t, some t)

abbrev Image (Op Cut : Type) := List (List (Instr Op Cut))

def erase (p : Program T Op Cut) : Image Op Cut := p.map fun f => f.blocks.map Prod.snd

end Vive.Language
