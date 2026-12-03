-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Trace
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Demands

/-!
# Replaying exactly the same execution with a new supplier

A replacement need only provide the opaque responses recorded along
this tree, at their actual input, memory and host states. Conversely
each of those responses is necessary to reproduce the same tree.
The result transfers to a certified worker under another policy and
provider oracle satisfying the typed native contract.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

variable {oracle other : Provider.Oracle σ} {policy alternative : RunPolicy}

theorem Records.replay {run : Runs p supply name args prior m h ok out n k} (info : Records run tree)
    (ready : Meets replace_ (tree.demands ⟨name,args,m,h,ok,out,n,k⟩)) :
    RecordsOf p replace_ name args prior m h ok out n k tree := by
  induction info with
  | external outside _ => exact ⟨_,.external outside (meets_cons.mp ready)⟩
  | done signal => exact ⟨_,.done signal⟩
  | call req _ _ sub later =>
    obtain ⟨child,tail⟩ := meets_append.mp ready
    exact RecordsOf.call req (sub child) (later tail)
  | release req _ ih => exact RecordsOf.release req (ih ready)
  | text req eq _ ih => exact RecordsOf.text req eq (ih ready)
  | item req effect _ ih =>
    rw [Tree.demands_item _ effect] at ready
    exact RecordsOf.item req effect (ih ready)

theorem ProducesTree.replay_iff (before : ProducesTree prog supply name args m h ok out n k tree) :
    ProducesTree prog replacement name args m h ok out n k tree ↔
      Meets replacement (tree.demands ⟨name,args,m,h,ok,out,n,k⟩) := by
  obtain ⟨_,info⟩ := before
  constructor
  · rintro ⟨_,later⟩; exact later.needs
  · exact info.replay

namespace Certificate
open FrameOccupancy.Composition (Inputs)

theorem replay_iff (c : Certificate catalog g named root) (inputs : Inputs g.records c.worker.decl args)
    (current : Provider.Supplies g oracle (Typed.Reply g.records)) (changed : Provider.Supplies g other (Typed.Reply g.records))
    (seen : EmitsTree c.source root g policy oracle c.worker args m h ok out n k tree) :
    EmitsTree c.source root g alternative other c.worker args m h ok out n k tree ↔
      Meets (replies c.source.contracts (External g alternative other)) (tree.demands ⟨root,args,m,h,ok,out,n,k⟩) := by
  have src := (c.tree_iff inputs current).mpr seen
  exact (c.tree_iff inputs changed).symm.trans (src.replay_iff)

theorem independent (c : Certificate catalog g named root) (inputs : Inputs g.records c.worker.decl args)
    (current : Provider.Supplies g oracle (Typed.Reply g.records)) (changed : Provider.Supplies g other (Typed.Reply g.records))
    (closed : tree.demands ⟨root,args,m,h,ok,out,n,k⟩ = []) :
    EmitsTree c.source root g policy oracle c.worker args m h ok out n k tree ↔
      EmitsTree c.source root g alternative other c.worker args m h ok out n k tree := by
  constructor
  · intro seen
    apply (c.replay_iff inputs current changed seen).mpr
    simp [closed]
  · intro seen
    apply (c.replay_iff inputs changed current seen).mpr
    simp [closed]

end Certificate

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
