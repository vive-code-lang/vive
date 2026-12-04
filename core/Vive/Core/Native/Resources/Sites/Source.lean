-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Resources.Sites.Selection
import Vive.Core.Instantiation.ReachProof

/-! The site inventory is exactly the reachable managed drops. Each
site retains the source slot declaration, both control successors
and its original PC in the selected worker. -/
namespace Vive.Core.Native.Resources.Sites

structure At (q : CheckedProc) (s : Site) : Prop where
  local_ : q.LocalBody
  reachable : ProcFlow.Visited q.code s.pc
  command : q.code[s.pc]? = some (.step (.drop s.receiver) s.yes s.no)
  slot : ∃ d, q.decl.slots[s.receiver]? = some d ∧ d.ty = s.ty
  managed : eligible s.ty

private theorem found {slots : Array Slot} (got : site slots item = some s) :
    item = (.step (.drop s.receiver) s.yes s.no,s.pc) ∧
      ∃ d, slots[s.receiver]? = some d ∧ d.ty = s.ty ∧ eligible s.ty := by
  unfold site at got
  split at got <;> try contradiction
  obtain ⟨d,read,next⟩ := Option.bind_eq_some.mp got
  change (do guard (eligible d.ty); return _) = some s at next
  by_cases ok : eligible d.ty
  · simp [ok,guard] at next
    subst s
    exact ⟨rfl,d,read,rfl,ok⟩
  · simp [ok,guard] at next
    contradiction

theorem selected (all : selection q = .ok xs) : s ∈ xs ↔ At q s := by
  unfold selection at all
  cases eq : q.reachable with
  | error why => rw [eq] at all; contradiction
  | ok rows =>
    rw [eq] at all
    cases all
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨item,present,hit⟩
      obtain ⟨rfl,d,lookup,same,eligible⟩ := found hit
      obtain ⟨scope,path,pc⟩ := (CheckedProc.reachable_iff eq).mp present
      exact ⟨scope,path,pc,⟨d,by simpa using lookup,same⟩,eligible⟩
    · rintro ⟨scope,path,pc,⟨d,index,same⟩,eligible⟩
      refine ⟨_,(CheckedProc.reachable_iff eq).mpr ⟨scope,path,pc⟩,?_⟩
      simp [site,index,same,eligible,guard]

end Vive.Core.Native.Resources.Sites
