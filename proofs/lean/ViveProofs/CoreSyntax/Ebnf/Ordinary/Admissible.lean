-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Procedure
import ViveProofs.CoreSyntax.Protocol.Nominal

/-! Type checking, frame selection and library resolution supply
    the lexical evidence for each original parameter. Explicit
    exit slots in the raw text have the spelling of the typed
    result, including the optional annotation and loan roots. -/
namespace ViveProofs.CoreSyntax.Ebnf.Ordinary
open Vive.Source (Field Signature Exit)
open Vive.Core (TypeScope)
open Linked (AuthoredWorker)
open Schemas.Groups (Supported Mention Individual Generated)
open FrameRules (RefWords)
open Protocol (GrantWord)

private theorem reference_ (refs : Supported modules s) (use_ : Mention s w) : RefWords w := by
  obtain ⟨f,state,_,source,src,sel⟩ := refs.selected use_
  have good := source.ready.toProper
  exact ⟨_,_,src,good.name,sel.key good⟩

theorem allowed (w : AuthoredWorker modules v m d p) : ∀ f ∈ w.original.frame.entry, Allowed f := by
  intro f mem
  cases f with
  | group text => exact reference_ w.references (.inl mem)
  | capability text =>
    apply w.authority.1.atom
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,mem,rfl⟩,Protocol.marker.mpr (w.canonical _ mem)⟩
  | slot x =>
    intro t ann
    have old := Layouts.Index.formal_iff.mpr mem
    have now := w.prepared.individuals.typed _ old (by simp [ann])
    obtain ⟨_,_,argument⟩ := w.typed.signature.2.1.target now
    simpa [Resolved.spelling,ann] using TypeWord.argument _ argument

def Visible (w : String) := ∀ n, Schemas.fieldName w ≠ Vive.Frontend.Layouts.hiddenName n

private theorem names (w : AuthoredWorker modules v m d p) (at_ : arg ∈ p.args) : Generated arg.name := by
  have mem := List.mem_map_of_mem (f := fun a : Vive.Core.Slot => a.name) at_
  rw [w.typed.signature.2.1.names] at mem
  obtain ⟨f,m,eq⟩ := List.mem_map.mp mem
  change f.name = arg.name at eq
  rw [←eq]
  exact w.prepared.individuals.names f m

private theorem occupied (scope : TypeScope) (h : Resolved.Occupied scope.resolve params e w (some ty) arg alive) : TypeWord ty := by
  unfold Resolved.Occupied at h
  dsimp only at h
  split at h
  · rename_i eq; rw [eq]; exact TypeWord.vacant
  · obtain ⟨_,_,source,roots,ann,read,_⟩ := h
    obtain ⟨_,form,_⟩ := (Types.resolve_iff scope).mp read
    exact ⟨source,roots,_,ann,form⟩

private theorem placeWord {args : List Vive.Core.Slot} (free : Visible text) (assigned : ∀ a ∈ args, Generated a.name)
    (read : Resolved.Mention (scope : TypeScope).resolve ps args e text n alive) : PlaceWord false text := by
  obtain ⟨kind,arg,spelling,hit,typed⟩ := read
  have eq : arg.name = n := eq_of_beq (List.find?_some (p := fun a : Vive.Core.Slot => a.name == n) hit)
  have key : n = Schemas.fieldName text := Text.Delimited.initial spelling
  have valid : Header.Name n := by
    rcases assigned arg (List.mem_of_find?_eq_some hit) with ok | ⟨k,_,hidden⟩
    · rwa [eq] at ok
    · exact (free k (key.symm.trans (eq.symm.trans hidden))).elim
  cases kind
  case none =>
    have same : text = n := congrArg String.mk (Text.Delimited.one.mp spelling).1
    rw [same]
    exact .inl valid
  case some t =>
    apply PlaceWord.typed (vacant := false) valid (occupied scope typed) (fun h => h)
    simpa [Header.vacancy] using (Text.Delimited.two.mp spelling).1

private theorem emitted {a b : Exit} {slots_ : List Vive.Core.Slot} (scope : TypeScope)
    (auth : Protocol.Written libs (Protocol.outgoing s a) caps)
    (group : ∀ t ∈ a.fields, Schemas.marked '%' t → RefWords t)
    (keep : Individual a b) (orig : ∀ x ∈ slots_, Generated x.name)
    (out : Resolved.Outputs scope.resolve ps slots_ inputs b returned)
    (before : t ∈ a.fields) (word : Visible t) : ResultWord t := by
  have including (edge : Exit) (fs : List Field) (mem : t ∈ edge.fields) : t ∈ edge.tokens fs := List.mem_append_right _ mem
  by_cases cap : t.startsWith "@"
  · exact .inr (.inr (auth.atom (List.mem_filter.mpr ⟨including _ _ before,cap⟩)))
  by_cases marked : Schemas.marked '%' t
  · exact .inr (.inl (group _ before marked))
  obtain ⟨_,read,_⟩ := out
  obtain ⟨_,_,exists_⟩ := read.member (including _ _ (keep _ before marked)) cap
  exact .inl (placeWord word orig exists_)

def Spellable (s : Signature) := ∀ t ∈ s.ok.fields ++ s.err.fields, Visible t

theorem admissible (w : AuthoredWorker modules v m d p) (plain : Spellable w.original.frame) : Admissible w.original.frame := by
  obtain ⟨_,yes,no⟩ := w.authority
  obtain ⟨_,_,_,y,n,_⟩ := w.typed.signature
  have group t (member : t ∈ w.original.frame.ok.fields ++ w.original.frame.err.fields) (key : Schemas.marked '%' t) :
      RefWords t := reference_ w.references (.inr ⟨member,key⟩)
  refine ⟨allowed w,?_,?_⟩
  · intro t mem
    exact emitted _ yes (fun a m => group a (List.mem_append_left _ m)) w.prepared.individuals.yes
      (fun _ => names w) y mem (plain t (List.mem_append_left _ mem))
  · intro t mem
    exact emitted _ no (fun a m => group a (List.mem_append_right _ m)) w.prepared.individuals.no
      (fun _ => names w) n mem (plain t (List.mem_append_right _ mem))

end ViveProofs.CoreSyntax.Ebnf.Ordinary
