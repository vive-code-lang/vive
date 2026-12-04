-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Types.Builtin
import ViveProofs.Surface.Rewrite.Arrays

/-! Forwarding preserves the defining module of each type. Same-origin
    types are spelled locally. A cross-module spelling carries a
    qualifier that identifies its defining owner. -/
namespace ViveProofs.Effects.Package
open Vive.Surface (Token Decl TypeRef)
open Vive.Surface.Package
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)

private def localType (m : Interface) (n : String) := m.types[n]?.map (fun d => (m,d))

private def publicType (m : Interface) (n : String) :=
  (m.types[n]?.filter (·.isPublic)).map (fun d => (m,d))

/-- Search a qualified import first and fall back to the complete
    local spelling if it has no such public type. -/
def TypeLookup (s : Scope) (m : Interface) (n : String) (out : Interface × Decl) :=
  match qualified n with
  | none => localType m n = some out
  | some (q,k) => ∃ owner, Binding s m q owner ∧
      (publicType owner k).or (localType m n) = some out

theorem lookup_iff (ok : Coherent s) : s.type m n = .ok out ↔ TypeLookup s m n out := by
  unfold Scope.type TypeLookup
  cases path : qualified n with
  | none => cases found : m.types[n]? <;> simp [localType,found,pure_ok]
  | some pair =>
    obtain ⟨alias,member⟩ := pair
    simp only [bind_ok,←binding_iff ok]
    apply exists_congr; intro owner
    refine and_congr_right fun _ => ?_
    cases picked : owner.types[member]? <;> cases found : m.types[n]? <;>
      simp [localType,publicType,picked,found,Option.filter,pure_ok]
    all_goals split <;> simp_all [pure_ok]

def spelling (s : Scope) (here owner : Interface) (d : Decl) :=
  if owner.origin = here.origin then d.name.text else
    reexportQualifier s here owner ++ "." ++ d.name.text

def Reference (s : Scope) (here from_ : Interface) (n t : Token) :=
  (∃ owner label, Intrinsic s from_ n.text owner label ∧ t = {n with text := builtinSpelling here owner label}) ∨
    (¬Builtin s from_ n ∧ ∃ owner d, TypeLookup s from_ n.text (owner,d) ∧ t = {n with text := spelling s here owner d})

theorem reference_iff (ok : Coherent s) : reexportName s m from_ n = .ok t ↔ Reference s m from_ n t := by
  unfold reexportName Reference
  cases form : s.builtin? from_ n.text with
  | some pair =>
    obtain ⟨owner,label⟩ := pair
    have has : Builtin s from_ n := ⟨_,_,intrinsic_iff.mp form⟩
    simp [←intrinsic_iff,form,has,pure,Except.pure,and_assoc]; exact eq_comm
  | none =>
    have no := builtin_none.mp form
    simp only [←intrinsic_iff,form,reduceCtorEq,exists_false,false_and,false_or,pure_bind,no,not_false_eq_true,true_and,
      bind_ok,lookup_iff ok,Prod.exists]
    apply exists_congr; intro owner
    apply exists_congr; intro d
    refine and_congr_right fun _ => ?_
    by_cases local_ : owner.origin = m.origin <;>
      simp only [spelling,beq_iff_eq,local_,↓reduceIte,pure_bind,pure_ok] <;> exact eq_comm

theorem reexport_builtin (coh : Coherent s) (from_ : Known s a) (src : Intrinsic s a n.text owner label)
    (mode_ : BuiltinType label mode ty) :
    ∃ t where_, reexportName s b a n = .ok t ∧ Intrinsic s b t.text where_ label ∧ s.named b mode t.text = .ok ty := by
  obtain ⟨found,base⟩ := src.in_scope coh from_
  obtain ⟨ctx,call⟩ := rebound (here := b) found base
  exact ⟨_,ctx,(reference_iff coh).mpr (.inl ⟨_,_,src,rfl⟩),call,call.named mode_⟩

/-- Rewriting a nominal type and then interpreting its spelling in
    the receiving module recovers the defining module and declaration. -/
theorem spelling_type (coh : Coherent s) (local_ : Known s here) (reply : Known s owner)
    (found : owner.types[d.name.text]? = some d) (plain : '.' ∉ d.name.text.toList)
    (valid : owner.origin ≠ here.origin → d.isPublic) :
    s.type here (spelling s here owner d) = .ok (owner,d) := by
  apply (lookup_iff coh).mpr
  by_cases same : owner.origin = here.origin
  · unfold Known at reply
    rw [same,local_] at reply
    cases Option.some.inj reply
    have one : d.name.text.splitOn "." = [d.name.text] := (Text.splitOn_one _ '.').mpr ⟨rfl,plain⟩
    simp [spelling,TypeLookup,qualified,one,localType,found]
  unfold spelling TypeLookup
  simp only [same,↓reduceIte,joined plain]
  refine ⟨owner,(binding_iff coh).mp (retained_owner coh reply),?_⟩
  simp [publicType,found,valid same,Option.filter]

theorem reexport_nominal (coh : Coherent s) (local_ : Known s here) (reply : Known s owner)
    (found : owner.types[d.name.text]? = some d) (plain : '.' ∉ d.name.text.toList)
    (valid : owner.origin ≠ here.origin → d.isPublic) (nominal : ¬Builtin s from_ n) (src : s.type from_ n.text = .ok (owner,d)) :
    ∃ t, reexportName s here from_ n = .ok t ∧ s.type here t.text = .ok (owner,d) :=
  ⟨_,(reference_iff coh).mpr (.inr ⟨nominal,owner,d,(lookup_iff coh).mp src,rfl⟩),
    spelling_type coh local_ reply found plain valid⟩

inductive Rebased (s : Scope) (here owner : Interface) : TypeRef → TypeRef → Prop
  | named (ref : Reference s here owner n t) : Rebased s here owner (.named n) (.named t)
  | host : Rebased s here owner (.host t) (.host t)
  | result (success : Reference s here owner x a) (error : Reference s here owner y b) :
      Rebased s here owner (.result x y) (.result a b)

theorem reexported_iff (ok : Coherent s) : reexported s m from_ t = .ok out ↔ Rebased s m from_ t out := by
  constructor
  · cases t <;> simp only [reexported,bind_ok,reference_iff ok,pure_ok]
    case named => rintro ⟨_,ref,rfl⟩; exact .named ref
    case host => rintro rfl; exact .host
    case result => rintro ⟨_,one,_,two,rfl⟩; exact .result one two
  · intro h
    cases h <;> simp only [reexported,bind_ok,reference_iff ok,pure_ok]
    case named ref => exact ⟨_,ref,rfl⟩
    case result a b => exact ⟨_,a,_,b,rfl⟩

end ViveProofs.Effects.Package
