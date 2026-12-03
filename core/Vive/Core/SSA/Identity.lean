-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Core.IR.Retract
import Std.Data.TreeMap.Lemmas

/-! A site can establish from its published bindings and value row
    that lowering preserved the source operands. Slot bindings keep
    their source index. A register use identifies that index when
    its value is unique among the possible homes in its row. -/
namespace Vive.Core.SSA

private abbrev Row := Std.TreeMap Nat Value

private def inputHome (v : Value) (i : Nat) : Bool :=
  match v with
  | .input j => i == j
  | _ => true

private def uniqueHome (row : Row) (v : Value) (i : Nat) :=
  v != .vacant && inputHome v i && row.toList.all fun pair => pair.2 != v || i == pair.1

private theorem unique (h : uniqueHome row ((valueIn fixed row j).getD .vacant) i) : i = j := by
  unfold valueIn at h
  split at h
  · simp only [Option.getD_some,uniqueHome,Bool.and_eq_true,inputHome,beq_iff_eq] at h
    exact h.1.2
  cases at_ : row[j]? with
  | none => simp [uniqueHome,at_] at h
  | some v =>
    simp only [uniqueHome,at_,Option.getD_some,Bool.and_eq_true,List.all_eq_true] at h
    have same := h.2 _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr at_)
    simpa using same

private def slot (site : Site) (role : IR.Role) (b : Binding) : Option Nat :=
  if site.lowerBinding role b == b.home then some b.home else none

private def word (site : Site) (row : Row) (w : Word) : Option Arg :=
  match w with
  | .use v => if uniqueHome row v (site.homeOf v) then some (.reg (site.homeOf v)) else none
  | _ => some (site.lowerWord w)

private theorem original_word (h : word site row (bindWord fixed row live a) = some x) : x = a := by
  cases a <;> cases live <;> try exact Option.some.inj h.symm
  simp only [bindWord,if_true,word] at h
  split at h <;> try contradiction
  rename_i ok
  rw [unique ok] at h
  exact Option.some.inj h.symm

private theorem original_slot (h : slot site r b = some j) : j = b.home := by
  unfold slot at h
  split at h <;> first | exact Option.some.inj h.symm | contradiction

private theorem actual_slot (h : slot site r b = some j) : j = site.lowerBinding r b := by
  unfold slot at h
  split at h <;> try contradiction
  rename_i same
  exact (Option.some.inj h.symm).trans (eq_of_beq same).symm

private theorem actual_word (h : word site row a = some v) : v = site.lowerWord a := by
  cases a <;> try exact Option.some.inj h.symm
  simp only [word] at h
  split at h <;> first | exact Option.some.inj h.symm | contradiction

def preserves (row : Row) (site : Site) : Bool :=
  match site.instruction with
  | .step op .. => (op.traverse (slot site) (word site row)).isSome
  | _ => true

def original (g : Graph) (pc : Nat) := g.sites[pc]?.all (preserves g.values[pc]!)

/-- Check only the correspondence of operands to their original
    homes. This is independent of the stored liveness masks. -/
theorem Encodes.step (enc : Encodes g code) (keep : original g pc)
    (hit : code[pc]? = some (.step op y n)) : g.frame[pc]? = some (.step op y n) := by
  obtain ⟨site,s,live,at_,same,bound⟩ := enc pc op y n hit
  simp only [original,at_,Option.all_some,preserves,bound] at keep
  obtain ⟨out,done⟩ := Option.isSome_iff_exists.mp keep
  have current := Operation.traverse_eq_map _ (fun _ _ _ h => actual_slot h) (fun _ _ h => actual_word h) done
  rw [Operation.traverse_map] at done
  have prior := Operation.traverse_eq_map op (s' := fun _ i => i) (w' := id)
    (fun r i _ h => (original_slot h).trans (same r i))
    (fun _ _ h => original_word h) done
  rw [Operation.map_id] at prior
  rw [g.frame_eq,Array.getElem?_map,at_]
  simp only [Option.map,Site.lower,bound,←current,prior]

end Vive.Core.SSA
