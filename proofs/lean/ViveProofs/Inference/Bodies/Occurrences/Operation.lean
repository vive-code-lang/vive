-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Flow

/-! A successful lookup or declaration writes its
    binding site. Recording an expression stores
    its cell and optional selected procedure name. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

open Finalization (Key Slot)

private theorem updated {α β : Type} (m : SiteMap α) (f : α → β) (k : Key) (x : α) :
    (fun i => (m.insert k x)[i]?.map f) = insert (fun i => m[i]?.map f) k (f x) := by
  funext i
  by_cases h : k = i
  · subst i; simp [insert]
  · simp [insert,Std.HashMap.getElem?_insert,h,Ne.symm h]

theorem named (m : SiteMap Slot) (σ : Assignment) (k : Key) (x : Slot) :
    Finalization.sites (m.insert k x) σ = insert (Finalization.sites m σ) k (σ x.1,x.2) :=
  updated m (fun a => (σ a.1,a.2)) k x

theorem bound (m : SiteMap Var) (σ : Assignment) (k : Key) (i : Var) :
    Finalization.locals (m.insert k i) σ = insert (Finalization.locals m σ) k (σ i) := updated m σ k i

theorem stored (ok : Parser.Reads (Elaboration.stored e) q a z) (σ) : Wrote q z σ (save e) := by
  cases ok
  exact ⟨by simp [tape,save],rfl⟩

theorem require (ok : Parser.Reads (Elaboration.require c) q a z) (σ) : Wrote q z σ (demand (σ c.subject.2)) := by
  cases ok
  exact ⟨by simp [tape,operands,demands,Inference.demand,demand],rfl⟩

private theorem label_value (t : Token) (i : Var) (σ) (a : z.constraints = q.constraints)
    (b : z.exprs = q.exprs) (c : z.bindings = q.bindings.insert t.toSite.key i) (d : z.stored = q.stored) :
    Wrote q z σ (label t (σ i)) :=
  ⟨by simp [tape,a,label],by simp [marks,label,b,c,d,bound]⟩

private theorem record_value (site : Site) (i : Var) (target : Option CallTarget) (σ)
    (a : z.constraints = q.constraints) (b : z.exprs = q.exprs.insert site.key (i,target))
    (c : z.bindings = q.bindings) (d : z.stored = q.stored) :
    Wrote q z σ (record site (σ i) target) :=
  ⟨by simp [tape,a,record],by simp [marks,record,b,c,d,named]⟩

theorem note (ok : Parser.Reads (Elaboration.note s i callee) q v z) (σ) :
    v = i ∧ Wrote q z σ (record s (σ i) callee) := by
  unfold Elaboration.note track at ok
  split at ok <;> cases ok <;> exact ⟨rfl,record_value _ _ _ _ rfl rfl rfl rfl⟩

theorem bind (ok : Parser.Reads (Elaboration.bind t i index param) q a z) (σ) : Wrote q z σ (label t (σ i)) := by
  unfold Elaboration.bind track at ok
  split at ok
  all_goals obtain ⟨_,_,mark,last⟩ := (Parser.reads_bind ..).mp ok
  all_goals cases mark
  all_goals obtain ⟨_,_,state,run⟩ := (Parser.reads_bind ..).mp last
  all_goals cases state
  all_goals split at run <;> cases run
  all_goals exact label_value _ _ _ rfl rfl rfl rfl

theorem lookup (ok : Parser.Reads (Elaboration.lookup t) q l z) (σ) :
    q.locals[t.text]? = some l ∧ Wrote q z σ (label t (σ l.var)) := by
  unfold Elaboration.lookup track at ok
  split at ok
  all_goals obtain ⟨_,_,mark,last⟩ := (Parser.reads_bind ..).mp ok
  all_goals cases mark
  all_goals obtain ⟨_,_,state,run⟩ := (Parser.reads_bind ..).mp last
  all_goals cases state
  all_goals cases h : q.locals[t.text]? <;> simp only [h] at run
  all_goals first | (cases run; done) | split at run <;> cases run
  all_goals exact ⟨rfl,label_value _ _ _ rfl rfl rfl rfl⟩

end ViveProofs.Inference.Bodies.Occurrences
