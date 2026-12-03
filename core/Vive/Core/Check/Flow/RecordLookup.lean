-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Edits
import Vive.Core.Typing.Delta.Groups

/-! The producer and the allocated typing consult the same record
    declaration when retaining a partition at an unpack. -/
namespace Vive.Core.Check.Flow

open Typing (Env takeState fillGroup)
open Result

structure Products (scope : TransferScope) (g : Env) : Prop where
  places : ∀ src fields, partition scope.slot src fields = partition g.slot src fields
  ty : ∀ i, (scope.slot i).ty = g.ty i
  record : ∀ n, findDecl? scope.program.records Record.name n = g.record n

theorem Products.lookup (h : Products c g) (found : findRecord c.program n = .ok r) : g.record n = some r := by
  unfold findRecord at found
  rw [h.record] at found
  cases e : g.record n <;> simp_all

theorem retains_parents (s : SlotState) (i : Nat) : s.retains i = s.parents.contains i := by
  cases s <;> try rfl
  case child => apply Bool.eq_iff_iff.mpr; simp [SlotState.parents,SlotState.retains]
  case loan r => cases r <;> apply Bool.eq_iff_iff.mpr <;> simp [SlotState.parents,SlotState.retains,LoanOrigin.roots,List.contains_cons,or_assoc]

theorem retaining (s : Live) (i : Nat) :
    (List.range s.size).filter (s[i]!.retains ·) = (List.range s.size).filter (s[i]?.getD .vacant).parents.contains := by
  simp only [retains_parents,getElem!_def]
  cases s[i]? <;> rfl

@[simp] theorem fill_mark (s : Live) (v : Bool) (xs : List Nat) :
    xs.foldl (fun a i => mark a i v) s = fillGroup s xs (fun _ => if v then .live else .vacant) := rfl

theorem Products.payload (h : Products c g) (slot : Nat) (xs : List Nat) :
    Ensures (fun out => out = fillGroup (s.setIfInBounds slot (takeState g s (.unpack slot xs))) xs (fun _ => .live))
      (openPayload c s slot xs (partition c.slot slot xs)) := by
  unfold openPayload takeState Typing.retainedPartition
  simp only [Typing.partitioned,h.places,h.ty]
  by_cases place : partition g.slot slot xs
  · simp only [place,if_true,guard,pure_bind]
    cases g.ty slot <;> try exact Edits.out rfl
    · rename_i n args
      apply Edits.with_result
      intro r found
      simp only [h.lookup found]
      by_cases keep : r.isResource ∨ r.isScoped <;>
        simp [keep,retaining,mark,Array.set!,ensures_pure,fillGroup] <;> rfl
  simp only [if_neg place,guard]
  exact Edits.out rfl

end Vive.Core.Check.Flow
