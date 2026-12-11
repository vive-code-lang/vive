-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Language.Program

/-! Validate the local state on each outcome of a primitive, call or fork. -/

namespace Vive.Language

@[inline] def both (test : Bool → Bool) := test true && test false

def edge (r : Rules T Op Cut) (f : Proc T Op Cut) (t : T) (label : Nat) : Bool :=
  f.blocks[label]?.any fun b => r.fits t b.1

@[inline, simp] private def checkAt (r : Rules T Op Cut) (get : Nat → Option (Proc T Op Cut))
    (exits : T × T) (accept : T → Nat → Bool) (t : T) : Instr Op Cut → Bool
  | .prim op yes no => (r.prim op t).any fun outs => both fun b =>
      (pick outs b).all fun u => accept u (pick (yes,no) b)
  | .jump to => accept t to
  | .branch yes no => both fun b => accept t (pick (yes,no) b)
  | .ret b => r.fits t (pick exits b)
  | .tail callee => (get callee).any fun cal => r.fits t cal.entry &&
      both fun b => r.fits (pick cal.exits b) (pick exits b)
  | .call cut callee yes no => (r.split cut t).any fun parts => (get callee).any fun cal =>
      r.fits parts.1 cal.entry && both fun b =>
        (r.join cut (pick cal.exits b) parts.2).any fun u => accept u (pick (yes,no) b)
  | .fork cut l r' yes no => (r.split cut t).any fun parts =>
      (get l).any fun lf => (get r').any fun rf =>
        r.fits parts.1 lf.entry && r.fits parts.2 rf.entry && both fun bl => both fun br =>
          (r.join cut (pick lf.exits bl) (pick rf.exits br)).any fun u =>
            accept u (pick (yes,no) (bl && br))

def checkBlock (r : Rules T Op Cut) (p : Program T Op Cut) (f : Proc T Op Cut)
    (t : T) : Instr Op Cut → Bool :=
  checkAt r (p[·]?) f.exits (edge r f) t

def check (r : Rules T Op Cut) (p : Program T Op Cut) : Bool := p.all fun f =>
  edge r f f.entry 0 && f.blocks.all (fun (t,i) => checkBlock r p f t i)

/-- Build one lookup table per program and one per procedure. The list-based
    checker and this compiled traversal use the same instruction rules. -/
private def checkIndexed (r : Rules T Op Cut) (p : Program T Op Cut) : Bool :=
  let procs := p.toArray
  p.all fun f =>
    let code := f.blocks.toArray
    let accept := fun t (pc : Nat) => code[pc]?.any fun b => r.fits t b.1
    accept f.entry 0 && f.blocks.all (fun (t,i) => checkAt r (procs[·]?) f.exits accept t i)

@[csimp] private theorem check_eq : @check = @checkIndexed := by
  funext T Op Cut r p
  simp only [checkIndexed, List.getElem?_toArray]
  rfl

end Vive.Language
