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
  obtain ⟨shape,label⟩ := r k occupied
  exact ⟨shape,by simp [Interface.builtin,label,HashMap.mem_iff_contains.mp occupied]⟩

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
    have one : raw.splitOn "." = [raw] := (Text.splitOn_one _ '.').mpr ⟨rfl,std.plain⟩
    have path : qualified raw = none := by simp [qualified,one]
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

end ViveProofs.Effects.Package.Types
