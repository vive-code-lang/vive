-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Substitution
import Vive.Core.Reference.Provider.Determinism

/-!
# Deterministic source and physical trees

A single-valued native oracle makes every supplied local invocation
and native response single-valued. The lexical execution and all
intermediate states then have a unique public tree whenever the
invocation returns.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

variable {g : Checked} {oracle : Provider.Oracle σ} {policy : RunPolicy}

private theorem sameExternal (fixed : Provider.Functional oracle) (first : External g policy oracle name args m h b s n k)
    (second : External g policy oracle name args m h bit t after_ state) : b = bit ∧ s = t ∧ n = after_ ∧ k = state := by
  cases first with
  | worker f local_ run =>
    cases second with
    | worker a _ other =>
      cases Except.ok.inj (f.symm.trans a)
      obtain ⟨same,mem,host⟩ := Provider.Execution.unique (oracle := oracle) fixed run other
      cases same
      exact ⟨rfl,rfl,mem,host⟩
    | native a leaf _ =>
      cases Except.ok.inj (f.symm.trans a)
      simp [leaf] at local_
  | native f leaf run =>
    cases second with
    | worker a local_ _ =>
      cases Except.ok.inj (f.symm.trans a)
      simp [leaf] at local_
    | native a item other =>
      cases Except.ok.inj (f.symm.trans a)
      cases Option.some.inj (leaf.symm.trans item)
      obtain ⟨rfl,rfl⟩ := fixed run other
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem supplied_single (sigs : Contracts) (g : Checked) (policy : RunPolicy) (fixed : Provider.Functional oracle) :
    Single (replies sigs (External g policy oracle)) := by
  rintro d ⟨_,old,one⟩ b slots n k ⟨_,new,two⟩
  obtain ⟨bit,rfl,mem,host⟩ := sameExternal (oracle := oracle) fixed new old
  exact ⟨bit,two.symm.trans one,mem,host⟩

theorem Certificate.deterministic (c : Certificate catalog g named root)
    (inputs : FrameOccupancy.Composition.Inputs g.records c.worker.decl args)
    (supplied : Provider.Supplies g oracle (Typed.Reply g.records)) (fixed : Provider.Functional oracle)
    (first : EmitsTree c.source root g policy oracle c.worker args m h ok out n k tree)
    (second : EmitsTree c.source root g policy oracle c.worker args m h bit slots next state result) :
    bit = ok ∧ slots = out ∧ next = n ∧ state = k ∧ result = tree :=
  c.unique inputs supplied (supplied_single (oracle := oracle) _ g policy fixed) first second

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
