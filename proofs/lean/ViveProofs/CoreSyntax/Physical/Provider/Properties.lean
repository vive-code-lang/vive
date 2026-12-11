-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Provider.Typed
import ViveProofs.CoreSyntax.Physical.Provider.Syntax

/-! Properties of the physical worker, including the declared
    parameter roles, its callback and its resolved provider effect. -/
namespace ViveProofs.CoreSyntax.Physical.Provider
open Vive.Core (Slot)
open Vive.Source (Formal)

private theorem carry (h : Contract p wait text eff) (args : q.args = p.args) (yes : q.yes = p.yes) (no : q.no = p.no) :
    Contract q wait text eff := by
  cases h with
  | pure => exact .pure
  | effect text role sched slots id flag =>
    refine .effect text role sched (args.symm ▸ slots) ?_ flag
    simp only [Identity,Fresh,yes,no]
    exact id

private theorem provider_names (frame : Vive.Source.Signature) :
    (Vive.Frontend.providerFrame resolve leaf frame).formals.map Formal.name = frame.formals.map Formal.name := by
  unfold Vive.Frontend.providerFrame
  split <;> try rfl
  simp only [Id.run,pure,Id.instMonad]
  generalize eq : frame.entry.span _ = pair
  obtain ⟨pre,slots⟩ := pair
  have source := (cut_iff.mp eq).source
  repeat' first | rfl | split
  simp_all [Vive.Source.Signature.formals,List.filterMap_append]

namespace Typed
variable (typed : Typed v f d b p)
include typed

theorem name : Types.Declaration b.procedure.name ⟨p.name,p.params,p.keyParams,p.orderParams,p.floatFamily⟩ := by
  obtain ⟨_,_,c,_,_,_,_,_,_,rfl⟩ := typed
  exact c.parameters

theorem parameters : p.args.map (·.name) = b.procedure.frame.formals.map Formal.name := by
  obtain ⟨_,_,c,_,_,_,_,_,_,rfl⟩ := typed
  exact ((entry_names _ _).trans c.formals.1).trans (provider_names _)

/-- Both exits retain the provider's declared results after any
    receiver origin is supplied to the indirect worker. -/
theorem exits (ok : Bool) :
    let s := Vive.Frontend.providerFrame v.types.resolve (some b.target) b.procedure.frame
    Resolved.Outputs v.types.resolve p.params p.args s.entry
      (if ok then s.ok else s.err) (if ok then p.yes else p.no) := by
  obtain ⟨n,base,c,_,_,_,_,_,_,rfl⟩ := typed
  change Resolved.Outputs _ base.params (entryArgs _ base.args) _ _ (if ok then base.yes else base.no)
  have params : base.params = n.params := by rw [c.result]
  rw [params]
  unfold entryArgs
  split
  · exact (c.exits ok).resolved
  · exact c.exits ok

theorem named (args : ∀ f ∈ b.procedure.frame.formals, Header.Name f.name) : Named p.args := by
  intro s mem
  have hit := List.mem_map_of_mem (f := fun s : Slot => s.name) mem
  rw [typed.parameters] at hit
  obtain ⟨f,m,same⟩ := List.mem_map.mp hit
  change f.name = s.name at same
  rw [←same]
  exact args f m

theorem target : p.nativeLeaf = some b.target ∧ p.foreignMode = b.mode := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := typed
  exact ⟨rfl,rfl⟩

theorem callbackPrefix : p.callbackPrefix = (b.callback.map (·.2.length)).getD 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := typed
  rfl

theorem callback : Option.Rel (Callback v.types p) b.callback p.callback := by
  obtain ⟨_,_,_,_,_,_,cb,_,_,rfl⟩ := typed
  exact cb

theorem effect : Option.Rel (Annotation p) b.effect p.providerEffect := by
  obtain ⟨_,_,_,_,_,_,_,spec,_,rfl⟩ := typed
  generalize b.effect = e at spec ⊢
  cases spec with
  | none => exact .none
  | some h => exact .some (carry h rfl rfl rfl)

theorem abi : Option.Rel DirectABI b.abi p.cCall? := by
  obtain ⟨_,_,_,_,_,_,_,_,spec,rfl⟩ := typed
  exact spec

theorem effectSyntax (header : Header.Foreign words b) (source : b.effect = some (wait,spec)) :
    ∃ value, p.providerEffect = some value ∧ Contract p wait spec value ∧ Syntax spec := by
  have args : ∀ f ∈ b.procedure.frame.formals, Header.Name f.name := by
    cases header with
    | provider _ _ frame | region _ _ frame => exact fun _ m => frame.names m
  have ann := typed.effect
  rw [source] at ann
  generalize p.providerEffect = v at ann ⊢
  cases ann with | some got => exact ⟨_,rfl,got,Contract.syntax got (typed.named args)⟩

end Typed
end ViveProofs.CoreSyntax.Physical.Provider
