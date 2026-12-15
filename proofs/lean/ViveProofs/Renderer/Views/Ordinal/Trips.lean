-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.IterationProof
import ViveProofs.Renderer.Views.Ordinal.Updates

/-! Once the preheader succeeds, the modular induction value at
    the last comparison falls within the word range. A continuing
    comparison edge therefore proves that this lap is earlier. -/
namespace ViveProofs.Renderer.Views.Ordinal
open Vive.Core Reference Native.ViewC.Ordinal

open Optimizer.Elision (values Form)
variable {x y k : UInt64}

def Fits (w : Window) (s : Slots) (k : UInt64) :=
  ∃ base extent : UInt64, w.base.eval (values s) = base.toNat ∧ w.extent.eval (values s) = extent.toNat ∧
    w.span.fits base.toNat k.toNat extent.toNat

structure Opened (l : Schedule) (s : Slots) (x y k : UInt64) : Prop where
  start : l.start.eval (values s) = x.toNat
  stop : l.stop.eval (values s) = y.toNat
  count : l.trip.count? x.toNat y.toNat = some k.toNat
  pins : ∀ v k, (v,k) ∈ l.pins → values s v = k.toNat
  windows : ∀ w ∈ l.windows, Fits w s k

def Admitted (l : Schedule) (s : Slots) := ∃ x y k, Opened l s x y k

structure FinalTest (l : Schedule) (x y k : UInt64) (j : Nat) : Prop where
  ordinal : k.toNat = j + (if l.trip.postTest then 1 else 0)
  earlier : ∀ i < j, l.trip.testHolds x.toNat y.toNat i
  stop : ¬l.trip.testHolds x.toNat y.toNat j

theorem Opened.finalTest (opened : Opened l s x y k) : ∃ j, FinalTest l x y k j := by
  obtain ⟨j,n,passes,stops⟩ := l.trip.count_visits opened.count
  exact ⟨j,n,passes,stops⟩

theorem Opened.arguments {start : Slots} {test_ : Test} (opened : Opened l start x y k)
    (cells : Describes row start j s) (hit : test_.matches_ l row)
    (ra : readArg s test_.left = .ok a) (rb : readArg s test_.right = .ok b) :
    Same a.toNat ((x.toNat:Int)+l.trip.phase+(j:Int)*l.trip.step) ∧
      b.toNat = y.toNat ∧ test_.relation = l.trip.relation := by
  simp only [Test.matches_,Bool.and_eq_true,beq_iff_eq] at hit
  have left := cells.read hit.1.1 ra
  simp only [number,Schedule.test,Form.eval_plus,Form.eval_literal,opened.start,Int.one_mul] at left
  refine ⟨left,?_,hit.2⟩
  have right : Same b.toNat y.toNat := by
    have bound := hit.1.2
    simp only [Schedule.bound,Bool.or_eq_true,beq_iff_eq] at bound
    rcases bound with direct | pin
    · simpa only [number,opened.stop,Int.mul_zero,Int.add_zero] using cells.read direct rb
    obtain ⟨⟨v,w⟩,mem,use⟩ := List.any_eq_true.mp pin
    simp only [Bool.and_eq_true,beq_iff_eq] at use
    have stop := opened.stop
    rw [use.2,Form.eval_literal] at stop
    simpa [number,opened.pins _ _ mem,stop] using cells.read use.1 rb
  exact right.exact_ (by omega) (Int.ofNat_lt.mpr (UInt64.toNat_lt y))

private theorem fails (opened : Opened l start x y k) (final : FinalTest l x y k j)
    (cells : Describes row start j s) (hit : test_.matches_ l row) (took : Took test_ s) : False := by
  obtain ⟨a,b,ra,rb,taken⟩ := took
  obtain ⟨left,bv,rel⟩ := opened.arguments cells hit ra rb
  have reached := l.trip.last_in_word opened.count final.ordinal
  have av := left.exact_ reached.1 reached.2
  rw [rel,bv] at taken
  apply final.stop
  apply l.trip.active_of_word (i:=a.toNat)
  · exact taken
  · dsimp at reached
    omega

theorem Executed.passes (e : Executed edge s t) (opened : Opened l start x y k)
    (final : FinalTest l x y k j) (cells : Describes row start i s) (le : i ≤ j)
    (match_ : edge.applies l row) : i < j := by
  by_cases eq : i = j
  · subst i
    unfold Edge.applies at match_
    cases test_ : edge.test <;> simp only [test_,Option.any_some,Option.any_none] at match_
    · contradiction
    · have took := e.compared _ test_
      rcases Bool.or_eq_true_iff.mp match_ with hit | hit
      · exact (fails opened final cells hit took).elim
      · exact (fails opened final cells hit took.flipped).elim
  · omega

end ViveProofs.Renderer.Views.Ordinal
