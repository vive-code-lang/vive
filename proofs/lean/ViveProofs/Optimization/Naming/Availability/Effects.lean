-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.Frames
import ViveProofs.Optimization.Naming.Fixed

/-! At visited sites the SSA inventory is the raw instruction footprint. Fallible sites select by lookup. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
abbrev cfg (d : Proc) (code : Array Vive.Core.Instr) (calls : Signatures) := configuration d code calls (fun _ => [])

abbrev effect (d : Proc) (calls : Signatures) (pc : Nat) (ins : Vive.Core.Instr) :=
  footprint (deferredLiteral d) pc ins (returned d ins) (cleanup d) calls (fun _ => [])

variable {d : Proc} {code : Array Vive.Core.Instr} {calls : Signatures} {pc : Nat}

theorem width : (cfg d code calls).entry.size = d.slots.length := by
  change (d.slots.toArray.map (·.live)).size = _
  simp

theorem count : (cfg d code calls).heads.size = code.size := (heads ..).1

theorem reaches (h : ProcFlow.Visited code pc) (inside : pc < code.size) : (active code)[pc]?.getD false = true := by
  rw [(active_iff (by omega)).mpr ⟨inside,h⟩]; rfl

theorem effect_at (h : ProcFlow.Visited code pc) (found : code[pc]? = some ins) :
    (cfg d code calls).effects[pc]! = effect d calls pc ins := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  change (collect (deferredLiteral d) code (active code) (returned d) (cleanup d) calls (fun _ => [])).1[pc]! = _
  rw [getElem!_def,←Array.getElem?_toList,collected]
  simp [inside,atPC,reaches h inside,getElem!_def,found]

private theorem direct (h : inlineBefore code preds (pc+1) = some pc) (found : code[pc]? = some (.step op y n)) :
    op.canTakeFailure = false := by
  have one := (inline_before h).2
  unfold inlineBefore at h
  rw [one] at h
  simp [getElem!_def,found] at h
  exact h

private theorem infallible (entry : Array Bool) (effects preds) (hi : i < entry.size)
    (hit : (CFG.index entry code effects preds).previous k i = some (pc,v)) (found : code[pc]? = some (.step op y n)) :
    op.canTakeFailure = false := by
  let s := CFG.index entry code effects preds
  have last := last_write (head:=s.heads[k]!) (pc:=k) entry code preds effects hi
  simp only [CFG.previous] at hit
  split at hit <;> try contradiction
  dsimp only at last
  rw [hit] at last
  exact direct ((column_iff _ _ _ _ hi).mp last.1).2.1 found

theorem selected (inside : i < d.slots.length) (at_ : code[pc]? = some (.step op y n)) (may : op.canTakeFailure)
    (src : Dynamic.Selected (cfg d code calls) pc exit i v) :
    (Naming.changes (cfg d code calls).effects[pc]! exit).lookup i = some (.value v) := by
  rcases src.2 with eq | ⟨k,_,hit⟩
  · rwa [definition] at eq
  have hi : i < (cfg d code calls).entry.size := by rwa [width]
  have no := infallible _ _ _ hi hit at_
  rw [no] at may; contradiction

end ViveProofs.Optimization.Naming.Availability
