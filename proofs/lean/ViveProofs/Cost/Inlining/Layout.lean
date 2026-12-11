-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Export.Estimate
import Vive.Surface.Export.Body

/-! The inliner visits a sublist of the original rows after local
    declarations and already-established entry checks are removed. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

def homes (ls : List Line) := weight (Export.homes ·.words) ls
def slots (d : Declaration) (isRoot : Bool) := formals d isRoot + homes d.body.toList

theorem weighted {f : α → Nat} (hk : List.Sublist xs ys) : weight f xs ≤ weight f ys := by
  induction hk <;> simp only [Worklist.weight_nil,Worklist.weight_cons] at * <;> omega

private theorem group_length (word : α → String) (applyType : α → String → String)
    (xs : List α) (last : String) : (groupTypes word applyType xs last).length = xs.length := by
  unfold groupTypes
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons,List.length_cons,ih]

private theorem pushed (xs ns : List String) :
    ((sharedTypes (xs.filter (· != "-"))).reverseAux ns).length =
      ns.length + (xs.filter (· != "-")).length := by
  rw [List.reverseAux_eq,List.length_append,List.length_reverse,Nat.add_comm]
  unfold sharedTypes
  split <;> simp [group_length]

theorem leading (ls : Array Line) (i : Nat) (names : List String) :
    (leadingLocals ls i names).1.length ≤ names.length + homes (ls.toList.drop i) := by
  induction i,names using leadingLocals.induct ls with
  | case1 i names hi xs h acc ih =>
    rw [leadingLocals,dif_pos hi,h]
    have rows := List.drop_eq_getElem_cons (l := ls.toList) (i := i) (by simpa using hi)
    rw [Array.getElem_toList hi] at rows
    have value : Export.homes ls[i].words = (xs.filter (· != "-")).length := by rw [Export.homes,h]; rfl
    simp only [rows,homes,Worklist.weight_cons,value]
    simpa only [acc,dite_eq_ite,homes,pushed,Nat.add_assoc] using ih
  | case2 i names hi fail =>
    rw [leadingLocals,dif_pos hi]
    split
    · rename_i xs done_
      exact (fail _ done_).elim
    simp
  | case3 i names last => rw [leadingLocals,dif_neg last]; simp

theorem locals (d : Declaration) : (splitLocals d).1.length ≤ homes d.body.toList := by
  have h := leading d.body 0 []
  simp only [splitLocals]
  simpa using h

theorem raw (d : Declaration) : (splitLocals d).2.toList.Sublist d.body.toList := by
  unfold splitLocals
  cases leadingLocals d.body 0 []
  rw [Array.toList_extract]
  exact (List.take_sublist ..).trans (List.drop_sublist ..)

theorem trimmed {xs : Array α} (ordered : i ≤ j) :
    ((xs.extract 0 i) ++ (xs.extract j xs.size)).toList.Sublist xs.toList := by
  have pre : (xs.toList.take i).Sublist (xs.toList.take j) := by
    simpa [List.take_take,Nat.min_eq_left ordered] using List.take_sublist i (xs.toList.take j)
  have post : ((xs.toList.drop j).take (xs.size-j)).Sublist (xs.toList.drop j) := List.take_sublist ..
  simpa using pre.append post

def Intervals (ctx : Context) := ∀ (n : String) r, ctx.entryChecks[n]? = some r → r.start ≤ r.stop

theorem contents_sublist (within : Intervals ctx) : (contents ctx d ret).2.toList.Sublist d.body.toList := by
  have prev := raw d
  unfold contents
  dsimp only
  split
  · rename_i range _ got
    exact (trimmed (within _ _ got)).trans prev
  exact prev

theorem byValue (d : Declaration) (root : Bool) :
    (d.procedure.get!.frame.formals.filter (·.byValue)).length ≤ formals d root := by
  unfold formals
  split <;> first | exact Nat.le_refl _ | exact List.length_filter_le ..

end ViveProofs.Cost.Inlining
