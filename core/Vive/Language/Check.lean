-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Language.Program

/-! Validate the local state on each outcome of a primitive, call or fork. -/

namespace Vive.Language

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

end Vive.Language
