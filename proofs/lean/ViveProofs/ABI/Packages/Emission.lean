-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Native
import Vive.Core.Requirements.Closure
import ViveProofs.Exports.Emission

/-! Recover the complete public definition from a rendered host recipe. -/
namespace ViveProofs.ABI.Packages
open Vive.Core
open Vive.Compiler.Package (Recipe NativeProduct WordContract ProviderHeaders RenderPolicy)

/-- An internal cleanup emits the same worker with private-entry admission
    lifted. Its entry is omitted from the public header. -/
def hostWorker (r : Recipe) (q : CheckedProc) : CheckedProc :=
  if r.symbol.startsWith StorageProvider.cleanupPrefix then
    {q with decl := {q.decl with isPrivate := false}} else q

theorem hostWorker_name : (hostWorker r q).decl.name = q.decl.name := by
  unfold hostWorker; split <;> rfl

/-- The optional C++ companion changes the public header. The external
    definition still comes from the selected worker and its cancellation policy. -/
structure HostEmission (r : Recipe) (headers : ProviderHeaders) (product : NativeProduct)
    (g : Checked) (l : Native.Lowering) (q : CheckedProc) (w : Native.HostABI.Wrapper)
    (policy : RenderPolicy) : Prop where
  prepared : r.prepareUnit policy = .ok (g,l)
  selected : g.procedure r.root = .ok q
  wrapper : Native.HostABI.exportWrapper l.toModule (hostWorker r q) r.symbol
    { protectCancellation := Native.Mask.required g || policy.masked.contains r.symbol
      invalidInputs := r.entryRanges.map WordContract.invalidInput
      reborrow := r.reborrow, sharedFrame := r.sharedFrame
      cleanupFP := r.symbol.startsWith StorageProvider.cleanupPrefix &&
        (l.entryFP || (r.flags.testBit 4 && !r.symbol.startsWith StorageProvider.effectPrefix)) } = .ok w
  code : product.host?.map (·.code) =
    if r.symbol.startsWith StorageProvider.cleanupPrefix then none else some w.code
  included : w.code ∈ product.unit.definitions
  embedded : r.inlineHost? headers policy = .ok product.inline?
  companion : ∀ {form reborrow}, (form,reborrow) ∈ r.companions → ∃ code header,
    Native.HostABI.companion form l.toModule (hostWorker r q) r.symbol
      { protectCancellation := Native.Mask.required g || policy.masked.contains r.symbol
        invalidInputs := r.entryRanges.map WordContract.invalidInput, reborrow, sharedFrame := r.sharedFrame } = .ok (code,header) ∧
      code ∈ product.unit.definitions

private theorem branch {p : Prop} [Decidable p] {x y z : α}
    (h : (if p then x else y) = z) : x = z ∨ y = z := by
  split at h
  · exact .inl h
  · exact .inr h

theorem assembled (r : Recipe) (host : r.host) (emitted : Vive.Compiler.Package.render r headers policy = .ok product) :
    ∃ g l q w, HostEmission r headers product g l q w policy := by
  unfold Vive.Compiler.Package.render at emitted
  obtain ⟨⟨g,l⟩,prepared,emitted⟩ := Result.bind_ok emitted
  obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
  unfold Vive.Compiler.Package.renderUnit at emitted
  obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
  rw [host] at emitted
  obtain emitted|emitted := branch emitted <;>
    obtain emitted|emitted := branch emitted <;>
    obtain emitted|emitted := branch emitted
  all_goals
    rw [pure_bind] at emitted
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨q,selected,emitted⟩ := Result.bind_ok emitted
    obtain ⟨w,built,emitted⟩ := Result.bind_ok emitted
    obtain ⟨extra,made,emitted⟩ := Result.bind_ok emitted
    simp only [Std.HashSet.contains_empty, Bool.true_and] at built made
    obtain ⟨_,embedded,emitted⟩ := Result.bind_ok emitted
    rw [pure_bind] at emitted
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain emitted|emitted := branch emitted <;> obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
  all_goals
    obtain ⟨_,rendered,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,_,last⟩ := Result.bind_ok emitted
    cases last
    have present := Exports.wrapper_included _ rendered _ (List.mem_cons_self ..)
    refine ⟨g,l,q,w,prepared,selected,built,?_,List.mem_append_right _ present,embedded,?_⟩
    · cases r.symbol.startsWith StorageProvider.cleanupPrefix <;> rfl
    intro form reborrow requested
    obtain ⟨⟨code,header⟩,member,companion⟩ := Requirements.mapM_member made requested
    have included : code ∈ w.code :: extra.map Prod.fst :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,member,rfl⟩)
    exact ⟨code,header,companion,List.mem_append_right _ (Exports.wrapper_included _ rendered code included)⟩

/-- Each opened worker uses its own bound frames and declared reborrow indices. -/
theorem execute_in_unit (r member : Recipe) (worker : r.host = false)
    (selected : member ∈ r :: others) (request : frame ∈ member.splitFrames)
    (emitted : Vive.Compiler.Package.renderUnit r g l types headers policy {} others = .ok product) :
    ∃ q w, g.procedure member.root = .ok q ∧
      Native.HostABI.exportWrapper l.toModule q frame.symbol
        { protectCancellation := Native.Mask.required g || policy.masked.contains member.symbol
          form := .bound .execute, reborrow := frame.reborrow } = .ok w ∧
      w.code ∈ product.unit.definitions := by
  unfold Vive.Compiler.Package.renderUnit at emitted
  obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
  cases hp : policy.protect.contains r.symbol <;>
    simp only [worker,hp,Std.HashSet.contains_empty,Bool.false_eq_true,Bool.false_and,Bool.or_false,↓reduceIte,pure_bind] at emitted <;>
    split at emitted <;> split at emitted
  all_goals
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨output,generated,emitted⟩ := Result.bind_ok emitted
    obtain ⟨wrappers,inGroup,made⟩ := Requirements.mapM_member generated selected
    obtain ⟨_,_,made⟩ := Result.bind_ok made
    first
    | have _ : policy.protect.contains r.symbol = true := hp
      obtain ⟨_,_,made⟩ := Result.bind_ok made
    | skip
    obtain ⟨_,frames,done⟩ := Result.bind_ok made
    cases done
    obtain ⟨code,mem,built⟩ := Requirements.mapM_member frames request
    obtain ⟨q,read,built⟩ := Result.bind_ok built
    obtain ⟨w,emit,present⟩ := Result.bind_ok built
    cases present
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,defs,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,_,last⟩ := Result.bind_ok emitted
    cases last
    have inside : w.code ∈ output.flatten :=
      List.mem_flatten.mpr ⟨_,inGroup,List.mem_append_right _ mem⟩
    exact ⟨q,w,read,emit,List.mem_append_right _ (Exports.wrapper_included _ defs _ inside)⟩

/-- Each bound entry assigned to a worker unit contributes the execute
    wrapper of the selected procedure with the requested loan indices. -/
theorem execute_included (r : Recipe) (worker : r.host = false)
    (request : frame ∈ r.splitFrames) (emitted : Vive.Compiler.Package.render r headers policy = .ok product) :
    ∃ g l q w, r.prepareUnit policy = .ok (g,l) ∧ g.procedure r.root = .ok q ∧
      Native.HostABI.exportWrapper l.toModule q frame.symbol
        { protectCancellation := Native.Mask.required g || policy.masked.contains r.symbol
          form := .bound .execute, reborrow := frame.reborrow } = .ok w ∧
      w.code ∈ product.unit.definitions := by
  unfold Vive.Compiler.Package.render at emitted
  obtain ⟨⟨g,l⟩,prepared,emitted⟩ := Result.bind_ok emitted
  obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
  obtain ⟨q,w,facts⟩ := execute_in_unit r r worker (List.mem_cons_self ..) request emitted
  exact ⟨g,l,q,w,prepared,facts⟩

/-- A successful host emission includes the external wrapper as one
definition of the exact unit used to render the returned text. -/
theorem wrapper_included (r : Recipe) (host : r.host) (emitted : Vive.Compiler.Package.render r headers policy = .ok product)
    (adapter : product.host? = some w) : w.code ∈ product.unit.definitions := by
  obtain ⟨_,_,_,entry,h⟩ := assembled r host emitted
  have code := h.code
  split at code
  · simp [adapter] at code
  have same : w.code = entry.code := by simpa [adapter] using code
  exact same ▸ h.included

/-- When the public header contains an inline unit, that unit includes
the complete wrapper constructed for the selected symbol. -/
theorem embedded_included (r : Recipe) (host : r.host) (emitted : Vive.Compiler.Package.render r headers policy = .ok product)
    (header : product.inline? = some embedded) :
    embedded.symbol = r.symbol ∧ embedded.wrapper.code ∈ embedded.unit.definitions := by
  obtain ⟨_,_,_,_,h⟩ := assembled r host emitted
  have found := h.embedded
  rw [header] at found
  by_cases empty : (r.inlineBodies.isEmpty || policy.masked.contains r.symbol) = true
  · simp [Recipe.inlineHost?,empty,pure,Except.pure] at found
  simp only [Recipe.inlineHost?,if_neg empty,pure_bind] at found
  obtain ⟨_,_,found⟩ := Result.bind_ok found
  obtain ⟨_,_,found⟩ := Result.bind_ok found
  split at found
  -- A header with imports needs a checked descriptor layout.
  rotate_left
  obtain ⟨_,_,found⟩ := Result.bind_ok found
  all_goals
    obtain ⟨_,_,found⟩ := Result.bind_ok found
    obtain ⟨_,_,found⟩ := Result.bind_ok found
    obtain ⟨_,_,found⟩ := Result.bind_ok found
    obtain ⟨_,rendered,last⟩ := Result.bind_ok found
    obtain ⟨_,_,last⟩ := Result.bind_ok last
    obtain ⟨_,_,rendered⟩ := Result.bind_ok rendered
    obtain ⟨_,defs,done⟩ := Result.bind_ok rendered
    cases Except.ok.inj done
    have present := Exports.wrapper_included _ defs _ (List.mem_cons_self ..)
    cases last
    exact ⟨rfl,present⟩

/-- Select an actual generated definition. Header dispatch can
refer to a different private worker in its own translation unit. -/
def location (p : Vive.Compiler.Package.NativeProduct) (header : Bool) :=
  if header then p.inline?.map (fun h => (h.unit,h.wrapper))
  else p.host?.map (fun w => (p.unit,w))

theorem at_location (r : Recipe) (host : r.host) (emitted : Vive.Compiler.Package.render r headers policy = .ok product)
    (found : location product header = some (unit,adapter)) : adapter.code ∈ unit.definitions := by
  unfold location at found
  split at found
  · obtain ⟨h,here,loc⟩ := Option.map_eq_some'.mp found
    cases loc
    exact (embedded_included r host emitted here).2
  · obtain ⟨_,here,loc⟩ := Option.map_eq_some'.mp found
    cases loc
    exact wrapper_included r host emitted here

end ViveProofs.ABI.Packages
