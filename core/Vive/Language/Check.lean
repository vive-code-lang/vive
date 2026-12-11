-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! Check the local state on both exits of a primitive, call or fork.
The erased program carries only the instructions and their destinations. -/

namespace Vive.Language

def pick (v : α × α) (b : Bool) : α := if b then v.1 else v.2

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

def both (test : Bool → Bool) := test true && test false

def edge (r : Rules T Op Cut) (f : Proc T Op Cut) (t : T) (label : Nat) : Bool :=
  f.blocks[label]?.any fun b => r.fits t b.1

def checkBlock (r : Rules T Op Cut) (p : Program T Op Cut) (f : Proc T Op Cut)
    (t : T) : Instr Op Cut → Bool
  | .prim op yes no => (r.prim op t).any fun outs => both fun b =>
      (pick outs b).all fun u => edge r f u (pick (yes,no) b)
  | .jump to => edge r f t to
  | .branch yes no => both fun b => edge r f t (pick (yes,no) b)
  | .ret b => r.fits t (pick f.exits b)
  | .tail callee => p[callee]?.any fun cal => r.fits t cal.entry &&
      both fun b => r.fits (pick cal.exits b) (pick f.exits b)
  | .call cut callee yes no => (r.split cut t).any fun parts => p[callee]?.any fun cal =>
      r.fits parts.1 cal.entry && both fun b =>
        (r.join cut (pick cal.exits b) parts.2).any fun u => edge r f u (pick (yes,no) b)
  | .fork cut l r' yes no => (r.split cut t).any fun parts =>
      p[l]?.any fun lf => p[r']?.any fun rf =>
        r.fits parts.1 lf.entry && r.fits parts.2 rf.entry && both fun bl => both fun br =>
          (r.join cut (pick lf.exits bl) (pick rf.exits br)).any fun u =>
            edge r f u (pick (yes,no) (bl && br))

def check (r : Rules T Op Cut) (p : Program T Op Cut) : Bool := p.all fun f =>
  edge r f f.entry 0 && f.blocks.all (fun (t,i) => checkBlock r p f t i)

abbrev Image (Op Cut : Type) := List (List (Instr Op Cut))

def erase (p : Program T Op Cut) : Image Op Cut := p.map fun f => f.blocks.map Prod.snd

end Vive.Language
