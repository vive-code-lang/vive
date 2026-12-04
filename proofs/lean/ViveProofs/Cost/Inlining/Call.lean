-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Bindings

/-! An ordinary row emits its statement and optional label. An inline
    call also copies inputs and emits cleanup on both return paths. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

private theorem destination (h : destinations branches name s = .ok v t) : Growth s t 0 0 := by
  unfold destinations at h
  split at h
  all_goals first | contradiction | (obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj h; exact .refl ..) | skip
  obtain ⟨_,_,made,eq⟩ := ran h
  obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj eq
  exact fresh_growth made

theorem opened (h : enter f ln d params s = .ok call t) (root) :
    Growth s t (slots d root) (slots d root) ∧ call.bindings.copies.size ≤ slots d root := by
  obtain ⟨_,_,init,h⟩ := ran h
  obtain ⟨⟨_,_⟩,_,dest,h⟩ := ran h
  obtain ⟨_,_,args,h⟩ := ran h
  obtain ⟨_,_,good,h⟩ := ran h
  obtain ⟨_,_,bad,h⟩ := ran h
  obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj h
  obtain ⟨size,cp⟩ := bound_arguments root args
  have a := (fresh_growth init).plus (destination dest)
  have b := (fresh_growth good).plus (fresh_growth bad)
  exact ⟨by simpa using (a.plus size).plus b,cp⟩

private theorem clean (h : cleanup ln names lbl dest s = .ok v t) : Growth s t 0 (names.size+2) := by
  obtain ⟨_,_,lbl_,h⟩ := ran h
  obtain ⟨_,_,clear_,jump⟩ := ran h
  rw [forM_eq] at clear_
  have cleared := rows clear_ (fun _ => 0) (fun _ => 1) (fun _ _ _ _ _ => push_growth)
  rw [tick_zero,Worklist.weight_one,Array.length_toList] at cleared
  exact (((push_growth lbl_).plus cleared).plus (push_growth jump)).le (Nat.le_refl _) (by omega)

theorem closed (h : retire ln call s = .ok v t) : Growth s t 0 (2*call.bindings.copies.size+7) := by
  obtain ⟨_,_,left,h⟩ := ran h
  obtain ⟨_,before,right,h⟩ := ran h
  have both := (clean left).plus (clean right)
  have tail : Growth before t 0 3 := by
    dsimp only at h
    cases e : call.propagate <;> cases d : call.done_ <;>
      simp only [e,d,Bool.false_eq_true,if_false,if_true] at h
    all_goals obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj h
    all_goals constructor <;> simp <;> omega
  exact (both.plus tail).le (Nat.le_refl _) (by omega)

private theorem mark_only (h : prefixLine ln f key s = .ok v t) : Growth s t 0 1 := by
  cases key
  · obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj h
    exact .refl ..
  exact push_growth h

private theorem one_line (h : copyLine ctx f ln ins s = .ok v t) : Growth s t 0 1 := by
  unfold copyLine at h
  split at h
  · obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj h
    exact .refl ..
  exact push_growth h

def Chosen (ctx : Context) (x : String) (d : Declaration) := x ∈ ctx.selected ∧ ctx.declarations[x]? = some d

private theorem eligible_call (h : eligible ctx f (Source.statement words).2 = some (d,args)) :
    ∃ n, Export.direct words = [n] ∧ Chosen ctx n d := by
  unfold eligible at h
  split at h <;> try contradiction
  rename_i n params eq
  cases found : ctx.declarations[n]? <;> simp only [found,bind,Option.bind] at h
  · contradiction
  unfold guard at h
  split at h <;> try contradiction
  rename_i tested
  split at tested <;> try contradiction
  rename_i ok
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨n,by rw [Export.direct,eq]; rfl,Std.HashSet.mem_iff_contains.mpr (Bool.and_eq_true_iff.mp ok).1,found⟩

def Step (ctx : Context) (root : String) (ln : Line) (s t : State) : Option (Declaration × Surface.Export.Inlining.Call) → Prop
  | none => Growth s t 0 2
  | some (d,c) => ∃ n, Export.direct ln.words = [n] ∧ Chosen ctx n d ∧
      let width := slots d (n == root)
      c.bindings.copies.size ≤ width ∧ Growth s t width (1+width)

theorem prepared (h : prepare ctx f ln s = .ok result t) (root : String) : Step ctx root ln s t result := by
  unfold prepare at h
  cases e : Source.statement ln.words with
  | mk label ins =>
    simp only [e] at h
    obtain ⟨_,_,one,h⟩ := ran h
    have start := mark_only one
    cases via : eligible ctx f ins with
    | none =>
      simp only [via,pure_bind] at h
      obtain ⟨_,_,copy_,eq⟩ := ran h
      obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj eq
      exact start.plus (one_line copy_)
    | some pair =>
      obtain ⟨d,params⟩ := pair
      obtain ⟨n,selected,target⟩ := eligible_call (words:=ln.words) (by rw [e]; exact via)
      simp only [via] at h
      obtain ⟨call,_,req,eq⟩ := ran h
      obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj eq
      obtain ⟨delta,small⟩ := opened req (n == root)
      exact ⟨n,selected,target,small,by simpa using start.plus delta⟩

end ViveProofs.Cost.Inlining
