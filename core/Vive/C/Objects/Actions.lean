-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Template
import Vive.C.Objects.Copy

namespace Vive.C.Objects
structure Check where
  width : Nat
  test : Test
  deriving Repr, DecidableEq

def Check.accepts (data : ByteArray) (pos : Nat) (c : Check) := c.test.accepts (load data pos c.width)

abbrev Copies := Script Nat
abbrev Checks := Script Check

def Copies.apply (c : Copies) (src dst : ByteArray) (from_ to_ : Nat) :=
  (c.run []).foldl (fun bs (k,w) => memcpy src bs (from_+k) (to_+k) w) dst

def Checks.apply (c : Checks) (data : ByteArray) (base : Nat) :=
  (c.run []).all (fun (k,test) => test.accepts data (base+k))

def Copies.whole (n : Nat) : Copies := .step .root n .done

def Body.moves (b : Body) : Copies := b.template (fun a => [a.width])

def Atom.checks (a : Atom) := a.tests.map (Check.mk a.width)

def Body.checks (b : Body) : Checks := b.template Atom.checks

theorem Copies.whole_apply : (whole n).apply src dst off pos = memcpy src dst off pos n := rfl

theorem Body.moves_run (b : Body) : b.moves.run [] = (b.accesses 0).map fun a => (a.offset,a.atom.width) := by
  rw [moves,expanded]
  induction b.accesses 0 <;> simp [events, *]

theorem Body.moves_apply (b : Body) : b.moves.apply src dst off pos = b.copy src dst off pos := by
  rw [Copies.apply,moves_run,List.foldl_map]
  rfl

def Access.add (n : Nat) (a : Access) : Access := {a with offset := n + a.offset}

theorem Body.shift (b : Body) (base n : Nat) :
    b.accesses (n + base) = (b.accesses base).map (Access.add n) := by
  cases b with
  | scalar => rw [accesses,accesses]; rfl
  | loop | fields =>
    rw [accesses.eq_def,accesses.eq_def]
    dsimp only
    rw [List.map_flatMap]
    apply congrArg (List.flatMap · _)
    funext p
    rw [Nat.add_assoc]
    exact shift _ _ _
termination_by sizeOf b
decreasing_by all_goals exact Body.small (k := p.val.2) p.property

theorem Body.checks_apply (b : Body) : b.checks.apply data pos = b.valid data pos := by
  rw [Checks.apply,checks,expanded,List.all_flatMap,valid,show b.accesses pos = _ from b.shift 0 pos,List.all_map]
  apply congrArg ((b.accesses 0).all ·)
  funext a
  simp [events,Atom.checks,Access.valid,Check.accepts,Access.add,Function.comp_def]

end Vive.C.Objects
