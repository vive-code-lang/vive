-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Verifier

/-!
# Equality of the entire observed invocation tree

A source tree contains each request and public reply, its nested
retained invocation, and the state where execution resumes. The
physical projection includes the same information. The equivalence
is per tree, allowing nondeterministic suppliers. Forgetting the
tree recovers the ordinary execution propositions.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

open FrameOccupancy.Composition (Inputs)
variable {g : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ} {prog : Program}

def ProducesTree (prog : Program) (supplied : Supply σ) (name : String) (args : Slots) (m : Memory) (h : σ)
    (ok : Bool) (out : Slots) (n : Memory) (k : σ) (tree : Tree σ) :=
  RecordsOf prog supplied name args [] m h ok out n k tree

def EmitsTree (prog : Program) (name : String) (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (q : CheckedProc) (args : Slots) (m : Memory) (h : σ) (ok : Bool) (out : Slots) (n : Memory) (k : σ) (tree : Tree σ) :=
  ∃ raw body, Detailed g policy oracle q 0 (entrySlots q args) m h ok raw n k body ∧
    prog.publicSlots name raw = out ∧ prog.visibleTree body = tree

theorem produces_recorded : (∃ tree, ProducesTree prog supplied name args m h ok out n k tree) ↔
    Produces prog supplied name args m h ok out n k := by
  constructor
  · rintro ⟨_,run,_⟩; exact run
  · intro run
    obtain ⟨_,detail⟩ := Runs.records run
    exact ⟨_,run,detail⟩

theorem emits_recorded : (∃ tree, EmitsTree prog name g policy oracle q args m h ok out n k tree) ↔
    Emits prog name g policy oracle q args m h ok out n k := by
  constructor
  · rintro ⟨_,raw,_,info,eq,_⟩; exact ⟨raw,info.history.execution,eq⟩
  · rintro ⟨raw,run,eq⟩
    obtain ⟨_,seen⟩ := History.ofExecution run
    obtain ⟨_,info⟩ := recorded seen
    exact ⟨_,raw,_,⟨_,seen,info⟩,eq,rfl⟩

theorem Family.tree_iff (f : Family prog g) (ctx : Session g σ) (own : (prog.definition ctx.root).isSome) :
    ProducesTree prog (prog.environment ctx) ctx.root ctx.args ctx.mem ctx.host bit slots n k tree ↔
      EmitsTree prog ctx.root g ctx.policy ctx.oracle ctx.proc ctx.args ctx.mem ctx.host bit slots n k tree := by
  obtain ⟨member⟩ := f.covered ctx.selected own
  constructor
  · rintro ⟨_,info⟩
    exact f.forwardTree info member (Running.root ctx) rfl
  · rintro ⟨_,_,⟨_,_,info⟩,rfl,rfl⟩
    exact f.backwardTree info rfl member (Running.root ctx)

theorem direct_history : (∃ tree, EmitsTree prog name g policy oracle q args m h ok out n k tree ∧ tree.replies = replies_) ↔
    ∃ raw calls, History g policy oracle q 0 (entrySlots q args) m h calls ok raw n k ∧
      prog.publicSlots name raw = out ∧ prog.history calls = replies_ := by
  constructor
  · rintro ⟨_,⟨_,body,info,eq,rfl⟩,same⟩
    exact ⟨_,_,info.history,eq,(prog.visibleReplies body).symm.trans same⟩
  · rintro ⟨raw,calls,path,eq,same⟩
    obtain ⟨body,detail⟩ := recorded path
    refine ⟨_,⟨raw,body,⟨_,path,detail⟩,eq,rfl⟩,?_⟩
    rw [prog.visibleReplies,detail.replies,same]

namespace Certificate
variable (cert : Certificate catalog g named root)

def session (policy : RunPolicy) (inputs : Inputs g.records cert.worker.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records))
    (m : Memory) (h : σ) : Session g σ :=
  let c := cert.original
  ⟨policy,oracle,root,c.notes,c.worker,c.selected,c.available,c.typed,args,inputs,supplied,m,h⟩

theorem included : (cert.source.definition root).isSome := by
  apply cert.source.value
  change ((Owned.program catalog named g.records).source root).isSome
  rw [cert.original.authored]
  rfl

theorem tree_iff (inputs : Inputs g.records cert.worker.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records)) :
    ProducesTree cert.source (replies cert.source.contracts (External g policy oracle)) root args m h ok result n k tree ↔
      EmitsTree cert.source root g policy oracle cert.worker args m h ok result n k tree :=
  cert.family.tree_iff (cert.session policy inputs supplied m h) cert.included

theorem history_iff (inputs : Inputs g.records cert.worker.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records)) :
    (∃ tree, ProducesTree cert.source (replies cert.source.contracts (External g policy oracle)) root args m h ok result n k tree ∧
      tree.replies = trace) ↔
    ∃ raw calls, History g policy oracle cert.worker 0 (entrySlots cert.worker args) m h calls ok raw n k ∧
      cert.source.publicSlots root raw = result ∧ cert.source.history calls = trace := by
  simp only [cert.tree_iff inputs supplied]
  exact direct_history

end Certificate

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
