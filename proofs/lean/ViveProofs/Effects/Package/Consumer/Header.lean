-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Consumer.Resolution
import ViveProofs.Effects.Package.Headers.Order

/-! Every parameter of a visible callable has an explicit type
    after declaration collection and forwarding. Its references
    seed the type graph of the emitted header. -/
namespace ViveProofs.Effects.Package.Consumer
open Vive.Surface Vive.Surface.Package
open Inference.Package.Nominal (Needs needs_member)

def Complete (f : Member) := ∀ p ∈ f.params, p.type.isSome

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M} {trace : Manifest.Trace M} {n : String}

private theorem alias_key (h : Catalog.Extends m xs out ds) (hit : out.forwards[n]? = some d) :
    m.forwards[n]? = some d ∨ d.name.text = n := by
  by_cases yes : n ∈ xs.map Catalog.Entry.name
  · obtain ⟨e,mem,rfl⟩ := List.mem_map.mp yes
    have got := congrArg Prod.snd (h.read _ mem)
    change out.forwards[e.name]? = _ at got
    cases e <;> rw [hit] at got
    · cases got
    · cases Option.some.inj got; exact .inr rfl
  · exact .inl ((congrArg Prod.snd (h.keep _ yes)).symm.trans hit)

theorem declaration (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (mem : m ∈ i.modules) (slot : m.members[n]? = some f) (pub : f.public) : f.name.text = n ∧ Complete f := by
  obtain ⟨b,src,closed⟩ := cap.public_source mem
  cases (closed.member _ _).mp slot with
  | member hit =>
    have contents := cap.catalog.admitted _ src
    obtain ⟨name,mode,u,from_,d,at_,fn,r,val,exposed,direct,_,rfl⟩ := (contents.public pub).mp hit
    obtain ⟨_,_,typed,_⟩ := (contents.includes from_).authored at_ val exposed direct
    exact ⟨name,typed.2⟩
  | alias _ prev _ _ edge =>
    obtain ⟨_,entries,_,added,_⟩ := (cap.catalog.admitted _ src).directory
    refine ⟨?_,?_⟩
    · rw [edge.name]
      rcases alias_key (entries.append added) prev with empty|label
      · simp [Manifest.base] at empty
      · exact label
    intro p mem
    obtain ⟨_,_,ref,_,rfl⟩ := edge.arguments.mem_right mem
    rfl

structure UsedMember (m : Interface) (f : Member) : Prop where
  result : UsedType m f.result
  param : ∀ p ∈ f.params, UsedType m p.type.get!

theorem used (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (mem : m ∈ i.modules) (slot : m.members[n]? = some f) (pub : f.public) : UsedMember m f := by
  have order := (Headers.acquired cap (cap.exported.2.1.loaded _ mem) n).mpr (by
    simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,slot])
  have payload : f ∈ m.payload.functions ++ m.payload.finalizers :=
    Array.mem_append_left _ (Transport.exported_iff.mpr ⟨n,order,slot,pub⟩)
  constructor
  · intro name supplied
    exact needs_member payload (List.mem_append_left _ supplied)
  intro p hit name supplied
  obtain ⟨t,ref⟩ := Option.isSome_iff_exists.mp ((declaration cap mem slot pub).2 p hit)
  apply needs_member payload
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨p,Array.mem_toList.mpr hit,?_⟩
  simpa [ref] using supplied

theorem Ready.header (h : Ready s t m recv) (simple : Flat m) (refs : UsedMember m f) (hdr : Headers.Header s m f sig) :
    Headers.Header t recv f sig := by
  refine ⟨?_,hdr.modes,h.resolve simple refs.result hdr.result,hdr.effects⟩
  refine ⟨hdr.parameters.1,?_⟩
  intro i a b
  obtain ⟨name,read⟩ := hdr.parameters.2 i a b
  exact ⟨name,h.resolve simple (refs.param _ (Array.getElem_mem a)) read⟩

end ViveProofs.Effects.Package.Consumer
