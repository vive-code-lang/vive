-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Counter

/-! Induct on the remaining laps of a literal-counted scalar
    loop. Every physical comparison, assignment and backedge
    contributes one transition to its containing kernel. -/
namespace ViveProofs.Renderer.Views.Mapping.Counter
open Vive C.Views C.Views.Mapping C.Views.Program
open C.Views.Mapping.Fixed (Script Rows ticks section_)
variable {find : Resolver} {w : Worker} {m : Heap} {ks : List Saved}
variable {c : Script} {s : Slots} {x : UInt64}

private theorem test_ (key : word? w.vars c.counter = some k) (read : readWord s k = some x) :
    C.Views.test (lookup w.vars s) (Fixed.test c.counter c.limit) = some (decide (x.toNat < c.limit.toNat)) := by
  have less := condition ((asWord (Renderer.Views.cell key read)).lt (asWord (literal c.limit)))
  simpa [Fixed.test,Counted.operand,UInt64.lt_iff_toNat_lt] using less

private theorem loop (key : word? w.vars c.counter = some k)
    (branch : w.fetch l = some (.branch (Fixed.test c.counter c.limit) begin_ stop))
    (rows : Rows w c.counter k l begin_ c.body) (single : ticks c.body=1)
    (read : readWord s k = some x) (remain : x.toNat+n=c.limit.toNat) :
    March find w l stop s m ks (c.laps w.vars s n) := by
  have local_ : ClosedAt find w l := localRow branch (by simp)
  induction n generalizing s x with
  | zero =>
    refine .step local_ ?_
    rw [decision branch,test_ key read]
    simp only [show ¬ x.toNat < c.limit.toNat by omega,decide_false,Option.elim_some,Bool.false_eq_true,if_false]
    exact .done
  | succ n ih =>
    refine .step local_ ?_
    have small : x.toNat < c.limit.toNat := by omega
    rw [decision branch,test_ key read]
    simp only [small,decide_true,Option.elim_some,if_true]
    let r := fun (v : Slots) => c.laps w.vars v n
    change March find w begin_ stop s m ks ((section_ c.body w.vars c.counter s).bind r)
    apply extend_ (portion rows s)
    intro u done
    have next := final_ key rows read done
    rw [single] at next
    change readWord u k = some (x+1) at next
    have max_ := c.limit.toNat_lt
    have fit : (x+1).toNat=x.toNat+1 := by
      rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
    exact ih next (by rw [fit]; omega)

theorem run (ready : Fixed.Matches w l c end_) (s : Slots) : March find w l end_ s m ks (c.apply w.vars s) := by
  cases ready with
  | loop key row gate body one =>
    apply writeStep (r:=fun u => c.laps w.vars u c.limit.toNat) row
    intro u done
    have first := written key (integer (literal 0)) done
    exact loop key gate body one first (by simp)

end ViveProofs.Renderer.Views.Mapping.Counter
