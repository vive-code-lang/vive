-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Types.Registry
import ViveProofs.Effects.Package.Headers.Header

/-! Closing a registry preserves the interpretation of every accepted
    type and every normalized callable signature in that scope. -/
namespace ViveProofs.Effects.Package.Types
open Vive.Surface Vive.Surface.Package
open Vive.Core.Result (bind_ok)

def primitive (s : Scope) (m : Interface) (name : String) (mode : ParamMode) :=
  (s.builtin? m name).bind fun (_,label) => builtinType? label mode

theorem Snapshot.primitive (st : Snapshot s t) (shape : Unchanged m next) :
    Types.primitive t next name mode = Types.primitive s m name mode := by
  unfold Types.primitive Scope.builtin?
  rw [shape.builtin]
  by_cases here : m.builtin name
  · simp [here]
  by_cases physical_ : name.contains '/'
  · cases key_ : qualified name with
    | none => simp [here,physical_,key_]
    | some pair =>
      obtain ⟨q,key⟩ := pair
      cases orig : s.modules[q]? with
      | none => simp [here,physical_,key_,st.missing orig,orig]
      | some owner =>
        obtain ⟨v,found,moved⟩ := st.retrieves orig
        by_cases ok : owner.builtin key <;> simp [here,physical_,key_,found,orig,moved.builtin,ok]
  · simp [here,physical_]

private def select (owner m : Interface) (shared local_ : Option Decl) :=
  (shared.map (fun d => (owner,d))).or (local_.map (fun d => (m,d)))

private theorem available (hs : Unchanged old owner) (hv : Unchanged m v) (choice : select old m x y = some (src,d)) :
    ∃ p, select owner v x y = some (p,d) ∧ Unchanged src p := by
  cases x <;> cases y <;> simp [select] at choice ⊢
  all_goals obtain ⟨rfl,rfl⟩ := choice; simp [hs,hv]

private theorem selected (st : Snapshot s t) (shape : Unchanged m v) (picked : TypeLookup s m name (owner,d)) :
    ∃ ctx, TypeLookup t v name (ctx,d) ∧ Unchanged owner ctx := by
  unfold TypeLookup at picked ⊢
  cases key_ : qualified name <;> rw [key_] at picked
  · change select m m none m.types[name]? = some (owner,d) at picked
    change ∃ ctx, select v v none v.types[name]? = some (ctx,d) ∧ Unchanged owner ctx
    rw [shape.types]
    exact available shape shape picked
  rename_i parts
  obtain ⟨q,label⟩ := parts
  obtain ⟨old,bind_,raw⟩ := picked
  obtain ⟨new_,bound,move⟩ := st.binding shape bind_
  change select old m (old.types[label]?.filter (·.isPublic)) m.types[name]? = some (owner,d) at raw
  obtain ⟨ctx,exists_,metadata⟩ := available move shape raw
  refine ⟨ctx,⟨new_,bound,?_⟩,metadata⟩
  change select new_ v (new_.types[label]?.filter (·.isPublic)) v.types[name]? = some (ctx,d)
  rwa [move.types,shape.types]

theorem Snapshot.type_ (st : Snapshot s t) (shape : Unchanged m next) (ok : s.type m name = .ok (owner,d)) :
    ∃ other, t.type next name = .ok (other,d) ∧ Unchanged owner other := by
  obtain ⟨next,read,preserved⟩ := selected st shape ((lookup_iff st.before).mp ok)
  exact ⟨next,(lookup_iff st.after).mpr read,preserved⟩

theorem Snapshot.named (st : Snapshot s t) (shape : Unchanged m v) (ok : s.named m mode name = .ok ty) :
    t.named v mode name = .ok ty := by
  unfold Scope.named at ok ⊢
  have rule := st.primitive (name := name) (mode := mode) shape
  unfold Types.primitive at rule
  rw [rule]
  cases prim : (s.builtin? m name).bind (fun (_,label) => builtinType? label mode) with
  | some val => rw [prim] at ok; exact ok
  | none =>
    simp only [prim,pure_bind] at ok ⊢
    obtain ⟨⟨owner,d⟩,val,ok⟩ := bind_ok ok
    obtain ⟨dst,read,eq⟩ := st.type_ shape val
    unfold Unchanged at eq
    have key_ : memberName dst.package dst.name d.name.text = memberName owner.package owner.name d.name.text := by rw [eq]
    simpa only [read,pure,Except.pure,Bind.bind,Except.bind,key_] using ok

theorem Snapshot.resolve (st : Snapshot s t) (shape : Unchanged m v) (ok : s.resolveTy m ref mode = .ok ty) :
    t.resolveTy v ref mode = .ok ty := by
  cases ref with
  | host => exact ok
  | named n => exact st.named shape ok
  | result a b =>
    unfold Scope.resolveTy at ok
    obtain ⟨_,first,ok⟩ := bind_ok ok
    obtain ⟨_,second,ok⟩ := bind_ok ok
    simpa only [Scope.resolveTy,st.named shape first,st.named shape second,Bind.bind,Except.bind] using ok

theorem Snapshot.header (st : Snapshot s t) (shape : Unchanged m v) (hdr : Headers.Header s m f sig) :
    Headers.Header t v f sig := by
  refine ⟨?_,hdr.modes,st.resolve shape hdr.result,hdr.effects⟩
  exact hdr.parameters.adapt (fun _ _ _ slot => ⟨slot.1,st.resolve shape slot.2⟩)

theorem Snapshot.signature (st : Snapshot s t) (shape : Unchanged m v) (read : resolvedSignature s m f = .ok sig) :
    resolvedSignature t v f = .ok sig := Headers.resolved_iff.mpr (st.header shape (Headers.resolved_iff.mp read))

end ViveProofs.Effects.Package.Types
