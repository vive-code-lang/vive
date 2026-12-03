-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Replay
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Stable

/-!
# Exact provider substitution

If the replacement supplies each requested opaque transition and
its responses at those inputs are unique, the completed original
execution determines all completed results under the replacement.
The requirement includes the intermediate memory and provider state.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

def Single (supply : Supply σ) := ∀ d : Demand σ, d.met supply → d.fixed supply

theorem Meets.fixed (yes : Meets supply ds) (single : Single supply) : Fixed supply ds :=
  fun d at_ => single d (yes d at_)

theorem ProducesTree.only (run : ProducesTree prog original name args m h ok out n k tree)
    (met : Meets replacement (tree.demands ⟨name,args,m,h,ok,out,n,k⟩))
    (fixed : Fixed replacement (tree.demands ⟨name,args,m,h,ok,out,n,k⟩)) :
    ProducesTree prog replacement name args m h bit slots next state result ↔
      bit = ok ∧ slots = out ∧ next = n ∧ state = k ∧ result = tree := by
  constructor
  · rintro ⟨_,seen⟩
    obtain ⟨_,record⟩ := run
    exact record.stable fixed seen
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact run.replay_iff.mpr met

namespace Certificate
open FrameOccupancy.Composition (Inputs)
variable {policy alternative : RunPolicy} {oracle other : Provider.Oracle σ}

theorem substitution (c : Certificate catalog g named root) (inputs : Inputs g.records c.worker.decl args)
    (current : Provider.Supplies g oracle (Typed.Reply g.records)) (changed : Provider.Supplies g other (Typed.Reply g.records))
    (seen : EmitsTree c.source root g policy oracle c.worker args m h ok out n k tree)
    (met : Meets (replies c.source.contracts (External g alternative other)) (tree.demands ⟨root,args,m,h,ok,out,n,k⟩))
    (fixed : Fixed (replies c.source.contracts (External g alternative other)) (tree.demands ⟨root,args,m,h,ok,out,n,k⟩)) :
    EmitsTree c.source root g alternative other c.worker args m h bit slots next state result ↔
      bit = ok ∧ slots = out ∧ next = n ∧ state = k ∧ result = tree :=
  (c.tree_iff inputs changed).symm.trans (((c.tree_iff inputs current).mpr seen).only met fixed)

theorem unique (c : Certificate catalog g named root) (inputs : Inputs g.records c.worker.decl args)
    (typed : Provider.Supplies g oracle (Typed.Reply g.records))
    (single : Single (replies c.source.contracts (External g policy oracle)))
    (first : EmitsTree c.source root g policy oracle c.worker args m h ok out n k tree)
    (second : EmitsTree c.source root g policy oracle c.worker args m h bit slots next state result) :
    bit = ok ∧ slots = out ∧ next = n ∧ state = k ∧ result = tree := by
  obtain ⟨_,a⟩ := (c.tree_iff inputs typed).mpr first
  obtain ⟨_,b⟩ := (c.tree_iff inputs typed).mpr second
  exact a.stable (a.needs.fixed single) b

end Certificate

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
