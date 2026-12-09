-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Decision
import ViveProofs.CoreSyntax.Ebnf.Nominal.Reference

/-! A single nominal header supplies its original words, typed
    members and a derivation of the storage production. -/
namespace ViveProofs.CoreSyntax.Composition
open Ebnf (Reference Written)
open Ebnf.Nominal (Approved Allocator nominal)
open Physical.Nominal (Source)
open Vive.Core (TypeScope Record)
open Vive.Core.Foreign (isCSymbol)
open Vive.Frontend (RecordHeader RecordSource)
open Vive.Frontend.Inputs (nominalHead)

instance : Decidable (Allocator a) :=
  match a with
  | none => .isTrue (fun _ impossible => nomatch impossible)
  | some x => decidable_of_iff (isCSymbol x.allocate ∧ isCSymbol x.release ∧ x.allocate ≠ x.release)
      ⟨fun h _ e => (Option.some.inj e) ▸ h,fun h => h x rfl⟩

instance : Decidable (Ebnf.Nominal.Disposer s) := by unfold Ebnf.Nominal.Disposer; infer_instance

instance : Decidable (Approved r) := decidable_of_iff ((r.isHostView → r.params = []) ∧ Allocator r.allocator ∧ Ebnf.Nominal.Disposer r.disposer)
  ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.concrete,h.symbols,h.dispose⟩⟩

def Nominal (g : Grammar.Rules) (scope : TypeScope) (path : String) (ln : RecordHeader) :=
  ∃ raw out, Source path ln raw ∧ Physical.Nominal.Read scope raw out ∧ Approved out ∧ Written g nominal (ln.words ++ ["\n"])

def nominalHeader (r : Reference md) (scope : TypeScope) (path : String) (ln : RecordHeader) :
    Decidable (Nominal r.rules scope path ln) := by
  let next (raw : RecordSource) := ∃ out, RecordSource.declaration scope.resolve raw = .ok out ∧ Approved out
  letI := found (RecordSource.header path ln) next (fun raw => found _ _ (fun _ => inferInstance))
  refine decidable_of_iff (nominalHead ln.words ∧ ∃ raw, RecordSource.header path ln = .ok raw ∧ next raw) ?_
  constructor
  · rintro ⟨n,raw,e,out,read,guards⟩
    have src := Physical.Nominal.header_iff.mp ⟨Physical.Nominal.start_iff.mp n,e⟩
    have h := (Physical.Nominal.declaration_iff scope).mp read
    exact ⟨raw,out,src,h,guards,r.nominalRules.declaration src h guards⟩
  · rintro ⟨_,_,src,h,guards,_⟩
    obtain ⟨prefix_,read⟩ := Physical.Nominal.header_iff.mpr src
    exact ⟨Physical.Nominal.start_iff.mpr prefix_,_,read,_,h.parse,guards⟩

end ViveProofs.CoreSyntax.Composition
