-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Visibility
import ViveProofs.CoreSyntax.Policy.Binding.Relation

/-! Each width of every open floating family enters the local
    body inventory. The scope used to specialize the source
    is the scope retained by the actual binding pass. -/
namespace ViveProofs.CoreSyntax.Policy.Families
open Vive.Core Admission
open Result (bind_ok)

def Emitted (scope : ProcedureScope) (d : Proc) (outputs : List Proc) :=
  ∃ widths, Check.floatImplementations scope d = .ok widths ∧ ∀ w ∈ widths, w ∈ outputs

theorem Emitted.extend (h : Emitted scope d xs) (include_ : ∀ w ∈ xs, w ∈ ys) : Emitted scope d ys := by
  obtain ⟨widths,run,all⟩ := h
  exact ⟨widths,run,fun w mem => include_ w (all w mem)⟩

private theorem included {xs : List Proc}
    (ok : (forIn xs init fun x prev => pure (.yield (x::prev)) : Result (List Proc)) = .ok out)
    (mem : w ∈ xs ∨ w ∈ init) : w ∈ out :=
  Binding.visit' (step:=fun z _ ys => pure (.yield (z::ys))) (fun ys => w ∈ ys)
    ok mem (by intro src _ ds; rw [Result.ensures_pure]; exact List.mem_cons.mpr)

theorem emitted (ok : bindBodies input false deps memo = .ok b) (trace : ScopeTrace input false deps memo b)
    (member : d ∈ trace.localScope.procs) (fam : d.floatFamily) : Emitted b.scope d b.source.procs := by
  obtain ⟨expanded,first,ok⟩ := bind_ok ok
  cases Except.ok.inj (first.symm.trans trace.expand)
  obtain ⟨parallel,pres,ok⟩ := bind_ok ok
  cases Except.ok.inj (pres.symm.trans trace.providers)
  obtain ⟨⟨lowered,workers,authored,residents⟩,sliced,ok⟩ := bind_ok ok
  have p := congrArg Prod.fst (Except.ok.inj (sliced.symm.trans trace.split))
  change lowered = trace.lowered at p
  subst lowered
  obtain ⟨initial,bind_,ok⟩ := bind_ok ok
  have q : initial = trace.localScope := Except.ok.inj (bind_.symm.trans trace.bind)
  rw [←q] at member
  obtain ⟨scope,attach,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨locals,run,ok⟩ := bind_ok ok
  have found : Emitted scope d locals := by
    apply Binding.visit (Emitted scope d) run member
    intro decl prev
    unfold Result.Ensures
    intro out one
    split at one
    · obtain ⟨ws,prepared,one⟩ := bind_ok one
      obtain ⟨more,added,one⟩ := bind_ok one
      cases Except.ok.inj one
      rintro (rfl|earlier)
      · exact ⟨ws,prepared,fun _ m => included added (.inl m)⟩
      · exact earlier.extend (fun _ m => included added (.inr m))
    · rename_i no
      have ne : d ≠ decl := by rintro rfl; contradiction
      repeat' first | obtain ⟨_,_,one⟩ := bind_ok one | split at one
      all_goals cases Except.ok.inj one; exact fun previous =>
        (previous.resolve_left ne).extend (fun _ m => List.mem_cons_of_mem _ m)
  have out_ : Emitted scope d (locals.reverse ++ headers deps) :=
    found.extend (fun _ m => List.mem_append_left _ (List.mem_reverse.mpr m))
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases authored <;> try simp only [pure_bind] at ok
  case' some => obtain ⟨_,_,ok⟩ := bind_ok ok
  all_goals
    have same := congrArg (fun v : BoundBodies => (v.scope,v.source.procs)) (Except.ok.inj ok)
    change (scope,locals.reverse ++ headers deps) = (b.scope,b.source.procs) at same
    rw [←(Prod.mk.inj same).1,←(Prod.mk.inj same).2]
    exact out_

end ViveProofs.CoreSyntax.Policy.Families
