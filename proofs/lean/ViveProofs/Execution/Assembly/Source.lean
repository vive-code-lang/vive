-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Assembly.Local
import ViveProofs.Execution.Source

/-! The public reference runner applies its assembly policy after specialization. Procedure analysis uses the preservation plan inferred for the specialized graph. -/
namespace ViveProofs.Execution.Assembly
open Vive.Core Vive.Core.Typing
open ViveProofs.Typing.Producer

open Reference

private theorem nominal (lower : lowerKeys p name = .ok g) : ViveProofs.Typing.Nominals g.declineAssembly.records := by
  obtain ⟨_,_,_,_,_,done,cut⟩ := KeyLower.lowerKeys_build lower
  change ViveProofs.Typing.Nominals g.records
  rw [cut.1]
  exact ViveProofs.Typing.rechecked_nominal done

theorem bodies (lower : lowerKeys p name = .ok g) (ok : Fragment g.declineAssembly (CallFrame.infer g)) :
    Bodies g.declineAssembly (CallFrame.infer g) := by
  intro b mem impl
  have form := ok.inspectable (nominal lower) mem impl
  have sig := (ok.1.2.2.2 _ mem).1
  obtain ⟨q,old,rfl⟩ := List.mem_map.mp mem
  by_cases asm : q.decl.isAssembly
  · exact recognized asm (lowered_header lower old asm) sig
  rw [q.assembly_kept asm] at form impl ⊢
  have c := context (plan:=CallFrame.infer g) (lowered_opaque lower) q
  have src := lowered_source lower old impl
  exact c.recognized rfl (src.recognized (c.symm.inspectable rfl (fun _ => .inferred g q) form))

private theorem granted (off : Typed.Unscheduled g) (names : (g.procs.map (·.decl.name)).Nodup) :
    Capabilities.Source g := by
  refine ⟨g,?_,fun _ mem => ⟨_,findDecl?_named names mem,.same⟩⟩
  unfold Typed.Unscheduled at off
  simp [Capabilities.check,off]
  rfl

private theorem implemented (code_ : Typed.Lowered g) (policy : Static g.declineAssembly plan)
    (lookup : g.declineAssembly.findProc? name = some q) (leaf : q.decl.nativeLeaf = none) : body q := by
  have size := (policy.2.2.2 q (findDecl?_member lookup).1).2.2.2
  rw [Checked.declined_find] at lookup
  obtain ⟨worker,old,rfl⟩ := Option.map_eq_some.mp lookup
  by_cases asm : worker.decl.isAssembly
  · split at size <;> try assumption
    rw [(worker.assembly_declined asm).2] at size
    contradiction
  rw [worker.assembly_kept asm] at leaf ⊢
  exact localBody code_ old leaf

/-- The entry and each reachable call in the interpreter, including
    an assembly fallback, have a declarative derivation from the
    compiler's binding, type and ownership evidence. -/
theorem issued (lib : Specialization.Library) (source : Specialization.Source p) (forms : RecordForms p.records)
    (lower : lowerKeys p name = .ok g) (fragment : Fragment g.declineAssembly (CallFrame.infer g))
    (ordinary : Typed.Unscheduled g.declineAssembly)
    (lookup : g.declineAssembly.findProc? name = some q) (leaf : q.decl.nativeLeaf = none) :
    ∃ n, Produced g.declineAssembly name n := by
  have names := distinct (Packages.Preparation.lowered_names lib.headers lower)
  have code_ := forced_code lib source lower
  have nominal_ : ViveProofs.Typing.Nominals g.declineAssembly.records := nominal lower
  obtain ⟨n,h⟩ := fragment.1.implicit (granted ordinary names) (bodies lower fragment)
    (preserves (CallFrame.inferred_valid g)) nominal_ names ⟨q,lookup,implemented code_ fragment.1 lookup leaf⟩
  have post := code_.decline h.typed
  have shapes := forms.perm (lowerKeys_records lower)
  exact ⟨n,h.typed,post.mono,post.keys,post.methods,shapes,(lowerKeys_interned lower).decline⟩

end ViveProofs.Execution.Assembly
