-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Policy
import ViveProofs.CoreSyntax.Policy.Coverage

/-! The resource checker resolves every permit against the
    selected implementation's instantiated formals. When the
    isolation query does not classify that call as safe, every
    inferred effect must lie within one of the resolved bounds. -/
namespace ViveProofs.CoreSyntax.Policy
open Vive.Core (Record Slot ProcInstance Result)
open Vive.Core.Effects (Context Flow Event Permit check infer)
open Header (bind_iff)

def parameters (ctx : Context) (target : ProcInstance) :=
  let d := (ctx.procs.get! target.name).decl
  d.args.map (fun slot => {slot with ty := slot.ty.subst (d.params.zip target.types)})

def Safe (ctx : Context) (target : ProcInstance) := ctx.isolation.callEffect target.name target.types = .safe

def Route (ctx : Context) (call target : ProcInstance) (bounds : List Bound) :=
  Safe ctx target ∨ ∃ flow, infer ctx call false = .ok flow ∧ Confined bounds flow.effects

def Accepted (ctx : Context) (call : ProcInstance) (ps : List Permit) :=
  ∃ target, ctx.program.selectMethod call = .ok target ∧
    ∃ bounds, Contextual ctx.program.records (parameters ctx target) ps bounds ∧ Route ctx call target bounds

private abbrev Step := Event → Unit → Result (ForInStep Unit)

private theorem verifies {move : Step} (one : ∀ e out, move e () = .ok out ↔ Within bs e ∧ out = .yield ()) :
    forIn events () move = .ok () ↔ Confined bs events := by
  unfold Confined
  induction events with
  | nil => simp [pure,Except.pure]
  | cons e es ih =>
    rw [List.forIn_cons,bind_iff,List.forall_mem_cons]
    simp only [one]
    constructor
    · rintro ⟨_,⟨h,rfl⟩,rest⟩; exact ⟨h,ih.mp rest⟩
    · rintro ⟨h,tail⟩; exact ⟨_,⟨h,rfl⟩,ih.mpr tail⟩

private theorem within_iff {bs : List Bound} {e : Event} :
    (bs.any fun b => match e.resource with
      | .input i fields => e.label == b.1 && i == b.2.1 && b.2.2.isPrefixOf fields
      | _ => false) ↔ Within bs e := by
  rw [List.any_eq_true]
  exact exists_congr (fun _ => and_congr Iff.rfl covers_iff)

private theorem finish (run : Result Unit) : (do run; pure ()) = run := by
  cases run <;> rfl

theorem safe_iff (v : Vive.Core.EffectVerdict) : (v == .safe) = true ↔ v = .safe := by
  cases v <;> constructor <;> intro h <;> first | rfl | cases h

theorem check_iff : check ctx call (.allows permissions) = .ok () ↔ Accepted ctx call permissions := by
  unfold check Accepted
  dsimp only
  rw [bind_iff]
  apply exists_congr
  intro target
  apply and_congr_right
  intro _
  rw [bind_iff]
  apply exists_congr
  intro bounds
  apply and_congr
  · exact bounds_iff
  unfold Route Safe
  split
  · rename_i yes
    simp [(safe_iff _).mp yes,pure,Except.pure]
  · rename_i no
    rw [safe_iff] at no
    simp only [no,false_or,pure_bind,bind_pure]
    rw [bind_iff]
    apply exists_congr
    intro flow
    apply and_congr_right
    intro _
    rw [finish]
    apply verifies
    intro e out
    dsimp only
    split
    · rename_i matches_
      have h : Within bounds e := within_iff.mp matches_
      simp [h,pure,Except.pure,bind,Except.bind,eq_comm]
    · rename_i bad
      have h : ¬Within bounds e := fun k => bad (within_iff.mpr k)
      simp [h,throw,bind,Except.bind]

theorem Accepted.parameters (ok : Accepted ctx call perms) (sel : ctx.program.selectMethod call = .ok target) :
    ∃ bs, Contextual ctx.program.records (Policy.parameters ctx target) perms bs ∧ Route ctx call target bs := by
  obtain ⟨_,select_,run⟩ := ok
  cases Except.ok.inj (select_.symm.trans sel)
  exact run

theorem Accepted.bound (ok : Accepted ctx call perms) (sel : ctx.program.selectMethod call = .ok target) (mem : p ∈ perms) :
    ∃ b, Resolved ctx.program.records (Policy.parameters ctx target) p b := by
  obtain ⟨_,resolved,_⟩ := ok.parameters sel
  obtain ⟨b,_,r⟩ := resolved.left mem
  exact ⟨b,r⟩

theorem Accepted.effects (ok : Accepted ctx call perms) (sel : ctx.program.selectMethod call = .ok target)
    (active : ¬Safe ctx target) :
    ∃ f, infer ctx call false = .ok f ∧ ∀ e ∈ f.effects, Covered ctx.program.records (Policy.parameters ctx target) perms e := by
  obtain ⟨bs,resolved,h⟩ := ok.parameters sel
  obtain ⟨f,seen,confined⟩ := h.resolve_left active
  exact ⟨f,seen,fun e m => (covered_iff resolved).mp (confined e m)⟩

theorem check_event (ok : check ctx call (.allows perms) = .ok ()) (sel : ctx.program.selectMethod call = .ok target)
    (active : ¬Safe ctx target) (flow : infer ctx call false = .ok f) (event : e ∈ f.effects) :
    Covered ctx.program.records (parameters ctx target) perms e := by
  obtain ⟨_,read,all⟩ := (check_iff.mp ok).effects sel active
  cases Except.ok.inj (read.symm.trans flow)
  exact all e event

theorem empty (ok : check ctx call (.allows []) = .ok ()) (sel : ctx.program.selectMethod call = .ok target)
    (active : ¬Safe ctx target) (flow : infer ctx call false = .ok f) : f.effects = [] := by
  cases h : f.effects with
  | nil => rfl
  | cons e es =>
    obtain ⟨_,m,_⟩ := check_event ok sel active flow (e := e) (by simp [h])
    cases m

end ViveProofs.CoreSyntax.Policy
