-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Decode

/-! Reification replaces a structural operation with ordinary calls or a word comparison. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open KeyLower
open Diagnostics.Specialization (raw ResultRows)
open Vive.Source (Instruction)
variable {w : String → Prop}

theorem Ground.suffix (h : Ground w ws) (tail : rest.headD "" ∉ heads) : Ground w (ws ++ rest) := by
  cases ws
  · exact Ground.plain tail
  intro known
  obtain ⟨dst,a,b,xs,eq,part⟩ := h known
  rw [eq]
  exact ⟨_,_,_,_,rfl,part⟩

def Ordered (w : String → Prop) (d : Proc) (bs : List (String × Ty)) (ins : Instr) :=
  ∀ {i left right y n}, ins = .step (.compareKeys i left right) y n → (slotAt d left).ty.subst bs = .word → w (slotAt d left).name

private def Commands (w : String → Prop) (pair : ResultRows) := ∀ cmd ∈ pair.1, Ground w cmd.words

private theorem fixed {pair : ResultRows} (new : pair.1.all (fun cmd => !heads.contains (cmd.words.headD ""))) :
    Commands w pair := by
  intro cmd mem
  exact Ground.plain (by simpa using List.all_eq_true.mp new cmd mem)

private theorem plainWord (h : Ground w (raw line)) : Commands w ([.text (raw line)],extra) := by
  simpa [Commands,Instruction.words]

private theorem jump (h : Ground w (raw line)) : Commands w ([.text (raw line),.text ["jump",name]],extra) := by
  simp only [Commands,List.forall_mem_cons,List.not_mem_nil,Instruction.words]
  exact ⟨h,Ground.plain (by simp [heads]),fun _ h => h.elim⟩

private theorem branch (h : Ground w (raw line)) : Commands w ([.text (raw line ++ ["->",a,b])],extra) := by
  intro cmd mem
  cases List.mem_singleton.mp mem
  exact h.suffix (by simp [heads])

private theorem order (h : w left) : Commands w ([.text ["value.cmp",dst,left,right],.text ["jump",name]],extra) := by
  simp only [Commands,List.forall_mem_cons,List.not_mem_nil,Instruction.words]
  exact ⟨Ground.order h,Ground.plain (by simp [heads]),fun _ h => h.elim⟩

private theorem command (ok : RetainsText ins → Ground w (raw line)) (cmp : Ordered w d bindings_ ins) :
    Ensures (Commands w) (reifyInstruction p called label d bindings_ locals line ins rest) := by
  unfold reifyInstruction
  dsimp only []
  split
  all_goals try solve | apply (ensures_pure _).mpr; exact fixed rfl
  rename_i op yes no
  split
  case h_9 =>
    rename_i noCall _ noHashRef noHash _ noEq noCmp noRef
    have keep := ok (by
      cases op
      case call => exact (noCall _ _ _ _ rfl).elim
      case hashRef => exact (noHashRef _ _ rfl).elim
      case hash => exact (noHash _ _ rfl).elim
      case equal => exact (noEq _ _ rfl).elim
      case compareKeys => exact (noCmp _ _ _ rfl).elim
      case relateRefs => exact (noRef _ _ _ _ rfl).elim
      all_goals exact ⟨rfl,fun h => by cases h⟩)
    repeat' first
      | simp only [ensures_pure]
      | exact plainWord keep
      | exact jump keep
      | exact branch keep
      | split
  all_goals repeat' first
    | simp only [ensures_bind,ensures_pure,ensures_throw]
    | exact fixed rfl
    | exact order (cmp rfl (eq_of_beq (by assumption)))
    | split
    | intro _

theorem reified (ok : RetainsText ins → Ground w (raw line)) (cmp : Ordered w d bindings_ ins)
    (run : reifyInstruction p called label d bindings_ locals line ins rest = .ok (commands,extra))
    (mem : item ∈ Diagnostics.Clone.segment bindings_ line commands extra) : Ground w item.words := by
  obtain left|right := List.mem_append.mp mem
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp left
    apply Ground.plain
    simp [Diagnostics.Clone.snapshot,Line.words,Instruction.words,heads]
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp right
  have issued := command (locals:=locals) (rest:=rest) (p:=p) (called:=called) (label:=label) ok cmp
  unfold Ensures at issued
  exact issued _ run _ hi

end ViveProofs.Execution.Specialization
