-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Sites.Model

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

open Machine
open Vive.Compiler.Correspondence

namespace Site

/-- A finite execution reaching an original instruction determines an
    aligned site in the selected graph, with exactly the same trace and
    the same values in the active and suspended frames. -/
theorem locate {pc : Nat} {raw : Vive.Compiler.Package.Body} (t : Surface.Selected linked src catalog root) (entry : t.selection.meaning.findProc? root = some proc)
    (path : Surface.Path t.selection.meaning policy oracle (.next (frame proc args) [] m) host trace
      (.next ⟨q,pc,slots⟩ stack after) state)
    (current : t.selection.meaning.findProc? name = some q) (inst : Selection.instanceOf t.named name = some i)
    (declaration : src.read i.name = some raw) (inside : pc < raw.code.size) :
    ∃ (loc : Site t) (main : CheckedProc) (tail : List Continuation),
      loc.instance_ = i ∧ loc.raw = raw ∧ loc.reconstructed = q ∧ loc.pc = pc ∧
      t.graph.findProc? root = some main ∧
      Surface.Path t.graph policy oracle (.next (frame main args) [] m) host trace
        (.next ⟨loc.selected,loc.actual,slots⟩ tail after) state ∧
      Alignment.Stack t.selection.meaning t.graph t.selection.forward.names q loc.selected stack tail := by
  obtain ⟨_,_,_,origin,found,_,_⟩ := t.selection.definition (t.reconstructed_covered current) inst
  cases Option.some.inj (origin.read.symm.trans declaration)
  cases Option.some.inj (found.symm.trans current)
  let c := t.selection.forward
  obtain ⟨_,main,rp,target_,body⟩ := c.lookup root c.rootMem
  cases Option.some.inj (rp.symm.trans entry)
  have local_ : proc.decl.nativeLeaf = none := by
    rw [body.header.2.1]
    simpa only [target_,Option.any_some,Option.isNone_iff_eq_none] using t.selection.local_
  have pair : Alignment.Related t.selection.meaning t.graph c.names (.next (frame proc args) [] m) (.next (frame main args) [] m) := by
    unfold frame
    rw [←Link.entrySlots_eq body.header.1]
    exact .next (body.enter local_) .nil
  obtain ⟨_,actual,matched⟩ := path.transfers c.lookup pair
  cases matched with
  | next aligned_ saved =>
    exact ⟨⟨i,raw,q,_,pc,_,inside,origin,aligned_⟩,main,_,rfl,rfl,rfl,rfl,target_,actual,saved⟩

/-- An arbitrary provider may run before and after the structural
    instruction. Its host state is constant throughout this segment. -/
theorem Query.continuations [Resources] {t : Surface.Selected linked src catalog root} {loc : Site t}
    (q : Query loc s ty k op) (cover : Covered t.selection) (cmd : loc.instruction = .step op y z)
    (policy : RunPolicy) (m : Memory) :
    ∃ pc, Alignment.Site t.selection.meaning t.graph t.selection.forward.names loc.reconstructed loc.selected
      (if q.eval.1 then y else z) pc ∧
      ∀ {σ : Type} (oracle : Provider.Oracle σ) host stack stop mem final,
        Provider.Execution t.graph policy oracle ⟨loc.selected,loc.actual,s⟩ stack m host stop mem final ↔
        Provider.Execution t.graph policy oracle ⟨loc.selected,pc,q.concrete.2⟩ stack m host stop mem final := by
  obtain ⟨pc,aligned_,runs⟩ := q.executes (pol := policy) (m := m) cover cmd
  exact ⟨pc,aligned_,fun _ _ stack _ _ _ => Sites.continues (runs stack).2⟩

end Site

end ViveProofs.Libraries.StructuralKeys
