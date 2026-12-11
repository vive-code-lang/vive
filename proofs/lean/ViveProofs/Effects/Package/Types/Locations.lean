-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Types.Vocabulary
import ViveProofs.Effects.Package.Consumer.Selection

/-! A successfully located nominal occupies its own simple name.
    Each intrinsic occupies a reserved or unclaimed spelling, so
    its successful interpretation has exactly its intrinsic role. -/
namespace ViveProofs.Effects.Package.Types
open Vive.Surface Vive.Surface.Package
open Std (HashMap)
open Consumer (Flat local_type remote_type nominal primitive_iff named_iff)

theorem Vocabulary.flat (r : Vocabulary m) : Flat m :=
  fun k hit => Inference.Package.Workers.unqualified (r k hit).1

theorem Vocabulary.read (r : Vocabulary m) {k : String} (hit : m.types[k]? = some d) :
    Symbols.Simple k ∧ m.builtin k = false := by
  have occupied : k ∈ m.types := by simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,hit]
  refine ⟨(r k occupied).1, Bool.eq_false_iff.mpr ?_⟩
  intro yes
  exact ((standard_iff _).mp yes).1 occupied

structure RegisteredType (s : Scope) (m : Interface) (d : Decl) : Prop where
  known : Known s m
  stored : m.types[d.name.text]? = some d

theorem Tables.located (ts : Tables s) (coh : Coherent s) (src : Known s m) (req : s.type m raw = .ok (owner,d)) :
    RegisteredType s owner d := by
  cases path : qualified raw with
  | none =>
    obtain ⟨rfl,slot⟩ := (local_type path).mp req
    exact ⟨src,by rw [(ts _ src).1 _ _ slot,slot]⟩
  | some parts =>
    obtain ⟨q,n⟩ := parts
    obtain ⟨pick_,slot,_⟩ := (remote_type path (ts _ src).2.flat).mp req
    have has := ((binding_iff coh).mp pick_).known coh
    exact ⟨has,by rw [(ts _ has).1 _ _ slot,slot]⟩

theorem Tables.incompatible (ts : Tables s) (coh : Coherent s) (src : Known s m) (req : s.type m raw = .ok (owner,d))
    (form : Intrinsic s m raw target label) : False := by
  have names := (ts _ src).2
  cases form with
  | local_ std =>
    have path : qualified raw = none := Text.unqualified std.plain
    obtain ⟨rfl,hit⟩ := (local_type path).mp req
    cases (names.read hit).2.symm.trans ((standard_iff _).mpr std)
  | located _ _ path hit std =>
    obtain ⟨pick_,slot,_⟩ := (remote_type path names.flat).mp req
    have origin := ((binding_iff coh).mp pick_).known coh
    have same := (binding_iff coh).mpr (.exact (m := m) hit)
    cases Except.ok.inj (same.symm.trans pick_)
    cases ((ts _ origin).2.read slot).2.symm.trans ((standard_iff _).mpr std)

theorem Tables.intrinsic (ts : Tables s) (coh : Coherent s) (src : Known s m)
    (ref : Intrinsic s m raw target label) (val : s.named m mode raw = .ok ty) : BuiltinType label mode ty := by
  rcases named_iff.mp val with role|⟨_,_,_,req,_⟩
  · obtain ⟨_,_,where_,kind⟩ := primitive_iff.mp role
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj ((intrinsic_iff.mpr ref).symm.trans (intrinsic_iff.mpr where_)))
    exact kind
  exact (ts.incompatible coh src req ref).elim

/-- For a nominal name, a local annotation and an ordinary value
    parameter select the same type or report the same lookup error. -/
theorem annotation_signature (ctx : Vive.Surface.Package.Names) (parameters : Array Token) (t : Token)
    (ordinary : ctx.owner.builtin t.text = false) (local_ : t.text.startsWith "host " = false)
    (atom : TypeRef.resultNames? t.text = none) :
    ((ctx.rewrite parameters).annotation t).map TypeRef.named =
      ctx.scopedRef parameters (.named t) := by
  simp [Names.rewrite,NameRewrite.localType,Names.scopedRef,TypeRef.mapNamesM,ordinary,local_,atom,Except.map]
  rfl

end ViveProofs.Effects.Package.Types
