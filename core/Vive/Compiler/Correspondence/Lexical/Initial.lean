-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Ports
import Vive.Core.Reference.Operations

/-! Entry slots may contain replicas of a borrowed byte input.
    Other uninitialized locals are vacant individually, including
    the output places of calls in a procedure with such replicas. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Initial

def empty (q : CheckedProc) (base i : Nat) :=
  base ≤ i && (q.decl.locals[i-base]?).any (·.byteSource.isNone)

theorem vacancy {q : CheckedProc} (h : empty q args.size i) : (entrySlots q args)[i]? = some none := by
  unfold empty at h
  obtain ⟨in_,loc⟩ := Bool.and_eq_true_iff.mp h
  cases at_ : q.decl.locals[i-args.size]? <;> simp [at_] at loc
  rename_i s
  rw [entrySlots,Array.getElem?_append_right (of_decide_eq_true in_),Array.getElem?_map,List.getElem?_toArray,at_]
  change some ((s.byteSource.bind (initialView args)).map Value.byteView) = _
  rw [loc]
  rfl

private def replica (base : Nat) (port : Port) (source : Slot × Nat) : Option Port :=
  match source.1.byteSource with
  | some (.input i) =>
    if port.slot = i ∧ i < base ∧ port.medium = .bytes then some {port with slot := base+source.2} else none
  | _ => none

def expanded (q : CheckedProc) (ps : Ports) : Ports :=
  ps ++ ps.flatMap fun p => q.decl.locals.zipIdx.filterMap (replica q.decl.args.length p)

theorem original (hold : (expanded q ps).hold env slots) : ps.hold env slots :=
  (List.forall_mem_append.mp hold).1

theorem expand {ps : Ports} {q : CheckedProc} {args : Slots} (n : args.size = q.decl.args.length)
    (hold : ps.hold env (entrySlots q args)) : (expanded q ps).hold env (entrySlots q args) := by
  unfold expanded Ports.hold
  rw [List.forall_mem_append]
  refine ⟨hold,?_⟩
  intro t hit
  obtain ⟨p,in_,loc⟩ := List.mem_flatMap.mp hit
  obtain ⟨⟨s,j⟩,where_,ref⟩ := List.mem_filterMap.mp loc
  change replica q.decl.args.length p (s,j) = some t at ref
  unfold replica at ref
  split at ref
  · rename_i src source
    split at ref
    · rename_i good
      obtain ⟨eq,inside,byte⟩ := good
      cases Option.some.inj ref
      obtain ⟨d,env_,k,slot⟩ := hold p in_
      rw [byte] at k
      cases d with
      | words _ => cases k
      | bytes b =>
        have here : args[src]? = some (some (.byteView b)) := by
          rw [entrySlots,eq,Array.getElem?_append_left (by omega)] at slot
          exact slot
        have init := entry_input_view q args (List.mem_zipIdx_iff_getElem?.mp where_) source here
        exact ⟨.bytes b,env_,byte.symm,by simpa [n,Borrow.encode] using init⟩
    · cases ref
  · cases ref

end Initial

end Vive.Compiler.Correspondence.Lexical
