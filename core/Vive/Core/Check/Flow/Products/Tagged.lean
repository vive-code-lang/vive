-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.CaseFields
import Vive.Core.Check.Flow.Products.Variants
import Vive.Core.Check.Flow.Products.Opening
import Vive.Core.Typing.Positions.Attribution

/-! A tagged constructor and its consuming case route all nested
    positions through the exact descriptor of the variant. -/
namespace Vive.Core.Check.Flow.Product
open Typing (Env Roots)
open Result

variable {c : TransferScope} {g : Env} {s : Live} {ids : List Nat} {held : Nat → Bool}

theorem Matched.inject_of_attributed (h : Matched c g) (schema : Schema g) (seen : Typing.Attributed g s)
    (types : Typing.HasOperands g (.inject dst tag ids)) (ran : transfer c pc held s (.inject dst tag ids) = .ok out) :
    Typing.Obligations g s (.inject dst tag ids) := by
  refine ⟨?_,fun b => .inr (fun _ named => h.injectMutable schema types ran (eq_of_beq b) named)⟩
  intro origin member
  have actual := Option.mem_toList.mp member
  have bounds := Bounded.inject types
  have body := schema.tagged bounds types.1.2 (by rw [actual]; rfl)
  obtain ⟨_,owner⟩ := Option.isSome_iff_exists.mp body.owner
  obtain ⟨key,raw⟩ := h.single schema bounds.1 owner
  obtain ⟨parent,loc,guard_,children,loans,_⟩ := source_inject raw ran
  have same := h.exact (h.slots _ ▸ raw) loc
  cases Option.some.inj (actual.symm.trans same)
  have live_ := survives (parent_ok guard_).1
  refine ⟨by simpa [LoanOrigin.roots,Kept] using live_,by simp,?_⟩
  rintro ⟨i,j⟩ slot
  have hit := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp slot)
  dsimp only
  split
  · rename_i loan
    exact fun _ => h.payloads loans hit loan
  rename_i owned
  intro named
  have kind := Bool.eq_false_iff.mpr owned
  have active := children i hit (by rw [h.ty,h.records.root]; exact body.child _ hit kind named)
  obtain ⟨name,eq⟩ := Option.isSome_iff_exists.mp named
  cases seen _ _ _ kind eq active
  exact ⟨body.direct eq,fun _ => by rw [eq]; exact active⟩

theorem Matched.inject (h : Matched c g) (schema : Schema g) (seen : Typing.Positioned g s)
    (types : Typing.HasOperands g (.inject dst tag ids)) (ran : transfer c pc held s (.inject dst tag ids) = .ok out) :
    Typing.Obligations g s (.inject dst tag ids) :=
  h.inject_of_attributed schema seen.attributed types ran

def Children (c : TransferScope) (src : Nat) (ids : List Nat) :=
  ∀ i ∈ ids, ((c.slot i).ty.scopeRoot? c.program.records).isSome → (c.slot i).exactRoot? = (c.slot src).exactRoot?

private theorem source_case (ran : transfer c pc held s (.caseOf src tag ids false) = .ok out) :
    Opening c s src ids ∧ Children c src ids := by
  dsimp only [transfer] at ran
  obtain ⟨_,action,_⟩ := bind_ok ran
  obtain ⟨_,ready,action⟩ := bind_ok action
  obtain ⟨_,fresh,action⟩ := bind_ok action
  obtain ⟨_,loop,_⟩ := bind_ok action
  refine ⟨opening ready fresh,?_⟩
  refine each (p := fun i => ((c.slot i).ty.scopeRoot? c.program.records).isSome →
    (c.slot i).exactRoot? = (c.slot src).exactRoot?) loop ?_
  intro i _ _ run
  constructor
  · repeat' first
      | exact ⟨_,(Except.ok.inj run).symm⟩
      | obtain ⟨_,_,run⟩ := bind_ok run
      | split at run
      | contradiction
  intro needed
  simp only [needed,Bool.or_true,↓reduceIte] at run
  split at run <;> try contradiction
  rename_i key lookup
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨_,_,run⟩ := bind_ok run
  split at run <;> try contradiction
  rename_i same
  exact (eq_of_beq same).trans lookup.symm

private theorem namedIndex (h : Matched c g) (raw : (c.slot i).exactRoot? = some name) :
    g.roots i = some (.exact ((g.caller.slots.map (·.name)).idxOf name) none) := by
  unfold Env.roots Typing.origins
  rw [←h.origins,exact_name raw]
  rfl

theorem Matched.caseOf (h : Matched c g) (schema : Schema g) (reuse : AccessFacts.Reuse c g)
    (secure : Typing.Protects g) (seen : Typing.ActiveOrigins g s)
    (types : Typing.HasOperands g (.caseOf src tag ids borrowed))
    (ran : transfer c pc held s (.caseOf src tag ids borrowed) = .ok out) :
    Typing.Obligations g s (.caseOf src tag ids borrowed) := by
  cases borrowed <;> try trivial
  obtain ⟨ready,fields⟩ := source_case ran
  intro origin member
  have actual := Option.mem_toList.mp member
  have bounds := Bounded.caseOf types
  have body := schema.tagged bounds types.1.2 (by rw [actual]; rfl)
  obtain ⟨stay,value⟩ := h.opening schema.signature reuse secure seen ready bounds.1 (Typing.payload_owns types.1.2) actual
  obtain ⟨_,owner⟩ := Option.isSome_iff_exists.mp body.owner
  obtain ⟨key,raw⟩ := h.single schema bounds.1 owner
  cases Option.some.inj (actual.symm.trans (namedIndex h raw))
  refine ⟨stay,fun _ => value,?_⟩
  rintro ⟨i,j⟩ slot
  have hit := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp slot)
  dsimp only
  split
  · intro arg; contradiction
  rename_i owned
  intro named
  have active := body.child _ hit (Bool.eq_false_iff.mpr owned) named
  have selected := fields i hit (by rw [h.ty,h.records.root]; exact active)
  exact ⟨body.direct (namedIndex h (selected.trans raw)),by simp⟩

end Vive.Core.Check.Flow.Product
