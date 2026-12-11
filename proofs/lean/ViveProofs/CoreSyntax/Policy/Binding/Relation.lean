-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ControlFlow.Spans
import ViveProofs.CoreSyntax.Policy.Transport.Line

/-! A source invocation can pass through several declaration
    transformations before it reaches the named body checker.
    Track its source worker and its row at each transformation. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core
open Transport (Direct)

structure Profile where
  name : String
  origin : String
  location : String
  params : List String
  external : Bool
  family : Bool

def profile (d : Proc) : Profile :=
  ⟨d.sourceName,d.origin,d.location,d.params,d.nativeLeaf.isSome || d.isMethod,d.floatFamily⟩

structure Stage (write : Line → Line → Prop) (src dst : Proc) : Prop where
  header : profile dst = profile src
  calls : ∀ ln ∈ src.body, Direct ln → ∃ row ∈ dst.body, write ln row

theorem Stage.at_index (h : Stage rel d q) {pc : Nat} (at_ : d.body[pc]? = some ln) (plain : Direct ln) :
    ∃ (i : Nat) (r : Line), q.body[i]? = some r ∧ rel ln r := by
  obtain ⟨r,m,keep⟩ := h.calls _ (Array.mem_of_getElem? at_) plain
  obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp m
  exact ⟨i,r,hit,keep⟩

abbrev Kept := Stage Eq

theorem Kept.same (h : profile dst = profile src) (body : dst.body = src.body) : Kept src dst :=
  ⟨h,fun l m _ => ⟨l,body.symm ▸ m,rfl⟩⟩

theorem Kept.refl (d) : Kept d d := same rfl rfl

theorem Kept.member (h : Kept d q) (mem : ln ∈ d.body) (plain : Direct ln) : ln ∈ q.body := by
  obtain ⟨_,hit,rfl⟩ := h.calls _ mem plain
  exact hit

theorem Kept.then_ (h : Kept a b) (k : Stage rel b c) : Stage rel a c :=
  ⟨k.header.trans h.header,fun _ m p => k.calls _ (h.member m p) p⟩

theorem Stage.then_ (h : Stage rel a b) (k : Kept b c) (active : ∀ x y, Direct x → rel x y → Direct y) : Stage rel a c := by
  refine ⟨k.header.trans h.header,fun x m p => ?_⟩
  obtain ⟨y,hit,same⟩ := h.calls _ m p
  exact ⟨y,k.member hit (active x y p same),same⟩

open ControlFlow in
theorem visit' {xs : List α} {step : (x : α) → x ∈ xs → β → Result (ForInStep β)} (P : β → Prop)
    (run : forIn' xs init step = .ok out) (loc : key ∈ xs ∨ P init)
    (each : ∀ x h v, Result.Ensures (Yields (fun w => key = x ∨ P v → P w)) (step x h v)) : P out := by
  induction xs generalizing init with
  | nil => cases Except.ok.inj run; simpa using loc
  | cons x xs ih =>
    rw [List.forIn'_cons] at run
    obtain ⟨head,hit,tail⟩ := Result.bind_ok run
    have push := each x (by simp) init
    unfold Result.Ensures at push
    have add := push head hit
    cases head with
    | done => contradiction
    | yield y =>
      refine ih tail ?_ (fun a h => each a (List.mem_cons_of_mem _ h))
      rcases loc with m | m
      · rcases List.mem_cons.mp m with same | m
        · exact .inr (add (.inl same))
        · exact .inl m
      · exact .inr (add (.inr m))

open ControlFlow in
theorem visit {xs : List α} {step : α → β → Result (ForInStep β)} (P : β → Prop)
    (run : forIn xs init step = .ok out) (loc : key ∈ xs)
    (each : ∀ x v, Result.Ensures (Yields (fun w => key = x ∨ P v → P w)) (step x v)) : P out :=
  visit' (step:=fun x _ v => step x v) P run (.inl loc) (fun x _ => each x)

end ViveProofs.CoreSyntax.Policy.Binding
