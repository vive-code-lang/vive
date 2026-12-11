-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.Variants
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Variant.Grammar
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Variant.Code

/-! Exact successful variant matching in the storage frontend.
    A named slot selects its referred nominal record. The reader
    checks the number and coverage of the tags, then emits the
    ordered arm script. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Record Line Result)
open Vive.Core.Syntax.Variants (matchValue)
open Vive.Source (splitClause)
open Header (Split splitClause_iff)
open Physical.Nominal (Sections sections_iff)
open Types (Each each_iff)
namespace Variant

def VariantOf (records : List Record) (p : Proc) (value : String) (r : Record) :=
  ∃ slot name args, p.slots.find? (·.name == value) = some slot ∧ slot.ty.referent = .named name args ∧
    records.find? (·.name == name) = some r

def Coverage (r : Record) (arms : List Arm) :=
  r.cases ≠ [] ∧ arms.length = r.cases.length ∧ ∀ c ∈ r.cases, c.1 ∈ arms.map Prod.fst

def Produced (records : List Record) (p : Proc) (line : Line) (value : String) (ws : List String) (out : Proc) :=
  ∃ r arms, VariantOf records p value r ∧ Arms ws arms ∧ Coverage r arms ∧ out = compile p line value arms

private theorem candidate (ok : matchValue records p line value ws = .ok out) : ∃ r, VariantOf records p value r := by
  unfold matchValue at ok
  split at ok <;> try contradiction
  rename_i s hit
  split at ok <;> try contradiction
  rename_i name args ty
  split at ok <;> try contradiction
  rename_i r record_
  exact ⟨r,s,name,args,hit,ty,record_⟩

private theorem installed (variant_ : VariantOf records p value r) :
    matchValue records p line value ws = .ok out ↔ ∃ arms, Arms ws arms ∧ Coverage r arms ∧ out = compile p line value arms := by
  obtain ⟨s,name,args,h,ty,chosen⟩ := variant_
  simp only [matchValue,h,ty,chosen]
  change (read ws >>= _) = .ok out ↔ _
  rw [Header.bind_iff]
  simp only [read_iff]
  apply exists_congr
  intro as_
  simp only [pure_bind]
  by_cases valid : Coverage r as_
  · have test : (!r.cases.isEmpty && as_.length == r.cases.length &&
        r.cases.all (fun c => (Std.HashSet.ofList (as_.map Prod.fst)).contains c.1)) := by simpa [Coverage,Std.HashSet.contains_ofList,and_assoc] using valid
    simp only [test,↓reduceIte,valid,true_and]
    change (Arms ws as_ ∧ (do
      let q ← forIn as_.zipIdx p fun pair state => pure (ForInStep.yield (visit line value p.body.size as_.length state pair))
      return q) = Except.ok out) ↔ _
    rw [List.forIn_pure_yield_eq_foldl,pure_bind]
    simp [compile,pure,Except.pure,eq_comm (a:=out)]
  · have no : ¬(!r.cases.isEmpty && as_.length == r.cases.length &&
        r.cases.all (fun c => (Std.HashSet.ofList (as_.map Prod.fst)).contains c.1)) := by simpa [Coverage,Std.HashSet.contains_ofList,and_assoc] using valid
    simp only [if_neg no,valid,false_and,and_false]
    simp [throw,bind,Except.bind]

theorem match_iff : matchValue records p line value ws = .ok out ↔ Produced records p line value ws out := by
  constructor
  · intro h
    obtain ⟨r,v⟩ := candidate h
    obtain ⟨arms,a,b,c⟩ := (installed v).mp h
    exact ⟨r,arms,v,a,b,c⟩
  · rintro ⟨_,arms,v,h,b,c⟩
    exact (installed v).mpr ⟨arms,h,b,c⟩

theorem checked (schema : Schema g) (grammar : Accepts g (.ref "storage-branches") ws)
    (read_ : matchValue records p line value ws = .ok q) :
    ∃ variant_ arms, VariantOf records p value variant_ ∧ Coverage variant_ arms ∧ Declared arms ∧ Arms ws arms ∧
      q.body.toList = p.body.toList ++ appended p line value arms ∧
      q.labels = (marks value p.body.size arms.length).reverse ++ p.labels := by
  obtain ⟨_,arms,v,src,cover_,rfl⟩ := match_iff.mp read_
  obtain ⟨other,parsed,named⟩ := (grammar_iff schema).mp grammar
  cases Except.ok.inj (parsed.symm.trans (read_iff.mpr src))
  exact ⟨_,arms,v,cover_,named,src,compiled ..,labels ..⟩

end Variant

end ViveProofs.CoreSyntax.Ebnf.StorageCall
