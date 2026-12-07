-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Homes
import ViveProofs.Diagnostics.Clone.Worker

/-! Each concrete clone keeps its original field homes. Their types are
    substituted in the same record parameters as the parent. Any extra
    key snapshot occupies fresh local storage. -/
namespace ViveProofs.Typing.Producer.Clones

open Vive.Core Vive.Core.KeyLower Check.Homes Result
open ViveProofs.Diagnostics.Clone (Blocks extend)

private def Fresh (xs ys : List Slot) := ∃ tail, ys = xs ++ tail ∧ Free tail

private def Snapshot (out : List Vive.Source.Instruction × Option (Slot × String)) := Free (out.2.toList.map Prod.fst)

private theorem empty : Snapshot (code,none) := free_nil
private theorem snapshot : Snapshot (code,some ({name := temp,ty := .word},src)) := by simp [Snapshot]

private theorem extra (p named key d bs locals line ins rest clock) :
    Result.Ensures Snapshot (reifyInstruction p named key d bs locals line ins rest clock) := by
  unfold reifyInstruction
  dsimp only
  repeat' first
    | exact empty
    | exact snapshot
    | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
    | split
    | intro _

private theorem blocks (h : Blocks sourceRows bs (reifyInstruction p named key d bs (clock := clock)) pcs xs start ys labels rows) : Fresh xs ys := by
  induction h with
  | nil => exact ⟨[],by simp,free_nil⟩
  | @cons locals pc ins rest code new start final labels rows made _ ih =>
    have clean := extra p named key d bs locals sourceRows[pc]! ins rest clock
    unfold Result.Ensures at clean
    have tail_ := clean _ made
    obtain ⟨later,eq,ok⟩ := ih
    exact ⟨new.toList.map Prod.fst ++ later,by rw [eq,extend,List.append_assoc],free_append.mpr ⟨tail_,ok⟩⟩

def concrete (bs : Bindings) (s : Slot) := {s with ty := s.ty.subst bs}

private theorem mapped (rec : Records p.records) (source : Materialized p proc) (bs : Bindings)
    (args : new.args = proc.decl.args.map (concrete bs)) (locals : Fresh (proc.decl.locals.map (concrete bs)) new.locals)
    (origin : new.layoutSite = proc.decl.layoutSite) (plain : new.floatFamily = proc.decl.floatFamily) : Ready p.records new := by
  refine ⟨⟨?_,?_⟩,plain.trans source.ready.2⟩
  · rw [args,free_map]; exact source.ready.1.1
  obtain ⟨tail,e,ready⟩ := locals
  have same : cells new = (cells proc.decl).map (Cell.subst bs) ++ tail.map cell := by
    simp only [cells,Proc.slots,args,e,List.map_append,List.map_map,Function.comp_def,←List.append_assoc]
    rfl
  rw [origin,same]
  exact (source.ready.1.2.substitution rec source.types bs).append ready

abbrev Sources (p : Checked) := Records p.records ∧ ∀ q ∈ p.procs, Materialized p q

theorem cloned (run : clone p named fallback inst symbol key clock = .ok v) (source : Sources p) : Ready p.records v := by
  unfold clone at run
  obtain ⟨q,hit,run⟩ := bind_ok run
  let d := q.decl
  have head := source.2 q (procedure_member hit)
  dsimp only at run
  split at run
  · rename_i native
    obtain ⟨_,_,run⟩ := bind_ok run
    cases run
    refine ⟨Clean.located ⟨?_,head.native native⟩,head.ready.2⟩
    simp only [free_map]
    exact head.ready.1.1
  simp only [pure_bind] at run
  split at run
  · cases run; exact head.ready
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨⟨ls,labels,body⟩,visit_,run⟩ := bind_ok run
  obtain ⟨_,_,_,_,moves⟩ := ViveProofs.Diagnostics.Clone.expand visit_
  have fresh := blocks moves
  cases run
  exact mapped source.1 head (d.params.zip inst.types) rfl fresh rfl rfl

end ViveProofs.Typing.Producer.Clones
