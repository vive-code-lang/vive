-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Decode

/-! Reification replaces a structural operation with ordinary calls or a word comparison. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open KeyLower
open Diagnostics.Specialization (raw ResultRows)
open Vive.Source (Instruction)
variable {w : String → Prop}

def Ordered (w : String → Prop) (d : Proc) (bs : List (String × Ty)) (ins : Instr) : Prop :=
  let scalar := fun i => (slotAt d i).ty.subst bs = .word
  let here := fun i => w (slotAt d i).name
  match ins with
  | .step (.compareKeys _ i _) .. => scalar i → here i
  | .step (.equal i j) .. => scalar i → here i ∧ here j
  | _ => True

private def Commands (w : String → Prop) (pair : ResultRows) := ∀ cmd ∈ pair.1, Ground w cmd.words

private theorem fixed {pair : ResultRows} (new : pair.1.all (fun cmd => !heads.contains (cmd.words.headD ""))) :
    Commands w pair := by
  intro cmd mem
  exact Ground.plain (by simpa using List.all_eq_true.mp new cmd mem)

private theorem plainWord (h : Ground w ws) : Commands w ([.text ws],extra) := by
  simpa [Commands,Instruction.words]

private theorem branch (h : Ground w (raw line)) : Commands w ([.text (raw line ++ ["->",a,b])],extra) := by
  intro cmd mem
  cases List.mem_singleton.mp mem
  exact h.suffix (by simp [heads])

private theorem command (ok : RetainsText ins → Ground w (raw line)) (cmp : Ordered w d bindings_ ins) :
    Ensures (Commands w) (reifyInstruction plan d bindings_ locals line ins rest) := by
  unfold reifyInstruction primitiveWords
  dsimp only []
  split
  all_goals try solve | apply (ensures_pure _).mpr; exact fixed rfl
  rename_i op yes no
  split
  case' h_2 => have keep := ok ⟨rfl,fun h => by cases h⟩
  case' h_10 =>
    rename_i noCall _ noHashRef noHash _ noEq noCmp noRef _
    have keep := ok (by
      cases op
      case call => exact (noCall _ _ _ _ rfl).elim
      case hashRef => exact (noHashRef _ _ rfl).elim
      case hash => exact (noHash _ _ rfl).elim
      case equal => exact (noEq _ _ rfl).elim
      case compareKeys => exact (noCmp _ _ _ rfl).elim
      case relateRefs => exact (noRef _ _ _ _ rfl).elim
      all_goals exact ⟨rfl,fun h => by cases h⟩)
  all_goals repeat' first
    | simp only [ensures_bind,ensures_pure,ensures_throw]
    | exact fixed rfl
    | exact branch keep
    | exact plainWord keep
    | exact plainWord (Ground.order (cmp (eq_of_beq (by assumption))))
    | exact plainWord (Ground.equal (cmp (eq_of_beq (by assumption))) (by intro h; simp_all))
    | split
    | intro _

theorem reified (ok : RetainsText ins → Ground w (raw line)) (cmp : Ordered w d bindings_ ins)
    (run : reifyInstruction plan d bindings_ locals line ins rest = .ok (commands,extra))
    (mem : item ∈ Diagnostics.Clone.segment leaves bindings_ line commands extra) : Ground w item.words := by
  obtain left|right := List.mem_append.mp mem
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp left
    apply Ground.plain
    simp [Diagnostics.Clone.snapshot,Line.words,Instruction.words,heads]
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp right
  have issued := command (locals:=locals) (rest:=rest) (plan:=plan) ok cmp
  unfold Ensures at issued
  exact issued _ run _ hi

end ViveProofs.Execution.Specialization
