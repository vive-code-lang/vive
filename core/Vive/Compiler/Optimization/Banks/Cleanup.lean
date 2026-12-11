-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Sweep
import Vive.Compiler.Optimization.Banks.Saved

/-! A common declaration layout gives the same cleanup on both
schedulers. Restored bank stacks belong to retained positions. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Correspondence.Scheduling (bankLayout)

structure Regular (ks : List Identity) (s : Slots) (marked : Mask) (out : Swept) : Prop where
  count : out.rows.length = ks.length
  size : out.slots.size = s.size
  empty : Empty out.rows marked

private theorem noSaved (ks : List Identity) : Empty (unkept ks) marked := by
  intro i k _ hit
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hit)
  rfl

private theorem replaced {rows old : List Identity} (source : Empty old full)
    (ok : Empty rows (full.filter (ValueInputs.retained d))) (keep : ValueInputs.retained d slot) :
    Empty (rows.set slot (old[slot]?.getD fallback)) (full.filter (ValueInputs.retained d)) := by
  intro i k absent hit
  by_cases same : slot = i
  · subst i
    have size := (List.getElem?_eq_some_iff.mp hit).1
    rw [List.getElem?_set_self (by simpa using size)] at hit
    cases hit
    cases was : old[slot]? with
    | none => rfl
    | some k =>
      apply source slot k _ was
      simpa [keep] using absent
  · rw [List.getElem?_set_ne same] at hit
    exact ok i k absent hit

theorem regular (source : Empty ks full) :
    Regular ks s (full.filter (ValueInputs.retained d)) (cleaned d s memory ks) := by
  apply (bankLayout d).foldlRecOn (motive := Regular ks s (full.filter (ValueInputs.retained d)))
  · exact ⟨by simp [unkept],rfl,noSaved _⟩
  intro rec prev _ mem
  obtain ⟨⟨slot,i⟩,_,rfl⟩ := List.mem_map.mp mem
  simp only [flush]
  split
  · exact ⟨by simpa using prev.count,prev.size,replaced source prev.empty (by assumption)⟩
  · split
    · exact ⟨prev.count,by simpa using prev.size,prev.empty⟩
    · exact prev

variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k d : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Mask}

theorem cleanup_tick (site : a.proc.code[pc]? = some (.step (.bank .cleanup) y n)) :
    let out := cleaned a.proc.decl s w.memory (keys ls)
    ∃ rows, tick p cfg policy i (state a pc s held ls w) = state a y out.slots held rows {w with memory := out.memory} ∧
      keys rows = out.rows := by
  obtain ⟨rows,run,identity⟩ := cleanup cfg (atFrame a pc s held ls) w y n
  refine ⟨rows,?_,identity⟩
  rw [active_tick,Scheduler.active]
  have code : (atFrame a pc s held ls).frame.proc.code[(atFrame a pc s held ls).frame.pc]! = .step (.bank .cleanup) y n :=
    Interleaving.hit site
  simp only [code,run]
  rfl

private theorem clearing (d : Proc) (terms : List (Slot × Nat)) (s : Swept) :
    ((terms.map (stamp d)).foldl (flush ks) s).slots = moveArgs s.slots (terms.filterMap (Provider.clearing d)) := by
  induction terms generalizing s with
  | nil => rfl
  | cons h t ih =>
    rw [List.map_cons,List.foldl_cons,ih,List.filterMap_cons]
    simp only [flush,stamp,Provider.clearing,ValueInputs.clearedSlot?]
    cases ValueInputs.retained d h.2 <;> cases (h.1.ty == Ty.word || h.1.ty == Ty.owner) <;> rfl

theorem accounted (d : Proc) (mem : Memory) (s : Slots) :
    Provider.Observed d (.bank .cleanup) s true (cleaned d s mem ks).slots := by
  have eq := clearing d d.slots.zipIdx (ks := ks) ⟨unkept ks,mem,s⟩
  change (cleaned d s mem ks).slots = moveArgs s (Provider.cleanup d) at eq
  rw [eq]
  exact .cleared

theorem together (h : Match env policy a.proc b.proc pc full s ls rs) (decl : bankLayout a.proc.decl = bankLayout b.proc.decl)
    (before : a.proc.code[pc]? = some (.step (.bank .cleanup) y n)) (after : b.proc.code[pc]? = some (.step (.bank .cleanup) y n)) :
    Move env p q cfg policy i j a b pc s held ls rs w := by
  let out := cleaned b.proc.decl s w.memory (keys ls)
  have sameA : cleaned a.proc.decl s w.memory (keys ls) = out := by simp only [out,cleaned,decl]
  have sameB : cleaned b.proc.decl s w.memory (keys rs) = out := by rw [←h.same]
  have valid := regular (s := s) (memory := w.memory) (d := b.proc.decl) h.fresh
  obtain ⟨r,first,k₁⟩ := cleanup_tick (ls := ls) (w := w) before
  obtain ⟨t,second,k₂⟩ := cleanup_tick (ls := rs) (w := w) after
  left
  rw [first,second]
  rw [sameA] at k₁ ⊢
  rw [sameB] at k₂ ⊢
  have width : r.size = ls.size := by
    have len := (congrArg List.length k₁).trans valid.count
    simpa using len
  exact .next ⟨h.seen.next after (.head _),valid.size.trans h.width,valid.size.trans (h.banks.trans width.symm),
    k₁.trans k₂.symm,k₁.symm ▸ valid.empty,h.history.step (.scheduled after (accounted ..))⟩

end Vive.Compiler.Optimization.Banks
