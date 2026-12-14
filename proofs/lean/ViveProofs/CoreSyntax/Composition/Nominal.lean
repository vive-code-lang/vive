-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Decision
import ViveProofs.CoreSyntax.Ebnf.Nominal.Reference

/-! Derive an immediate storage header or a type declaration with
    the physical spelling of its names. -/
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

/-- Storage type names can contain a literal hyphen. Keep the first token's
    column and join only adjacent pieces of a legal physical name. -/
def physicalNames (ts : List Vive.Surface.Token) := (ts.foldl add []).reverse
where
  add (rev : List Vive.Surface.Token) (t : Vive.Surface.Token) :=
    match rev with
    | u :: rest =>
      if u.line == t.line && u.column + u.text.length == t.column &&
          (u.text.endsWith "-" || t.text.startsWith "-") && Vive.Identifier.valid (u.text ++ t.text) true then
        {u with text := u.text ++ t.text} :: rest
      else t :: rev
    | [] => [t]

def locatedScalars (t : Vive.Surface.Token) : List (Nat × Nat × Char) :=
  (t.text.toList.zipIdx t.column).map fun (c,i) => (t.line,i,c)

/-- Every scalar retains its source row and column. -/
theorem physicalNames_spelling (ts : List Vive.Surface.Token) :
    (physicalNames ts).flatMap locatedScalars = ts.flatMap locatedScalars := by
  have go (rev xs : List Vive.Surface.Token) :
      (xs.foldl physicalNames.add rev).reverse.flatMap locatedScalars =
      rev.reverse.flatMap locatedScalars ++ xs.flatMap locatedScalars := by
    induction xs generalizing rev with
    | nil => simp
    | cons a more ih =>
      rw [List.foldl_cons,ih]
      cases rev with
      | nil => simp [physicalNames.add]
      | cons b bs =>
        simp only [physicalNames.add]
        split
        · rename_i h
          simp only [Bool.and_eq_true,beq_iff_eq] at h
          obtain ⟨⟨⟨line,col⟩,_⟩,_⟩ := h
          change b.column + b.text.data.length = a.column at col
          simp [locatedScalars,List.zipIdx_append,List.flatMap_append,List.append_assoc,line,col]
        · simp [List.flatMap_append,List.append_assoc]
  exact go [] ts

def TypeDeclaration (sg : Grammar.Rules) (path text : String) :=
  ∃ ts, Vive.Surface.lex path text 1 = .ok ts ∧ ts.back?.map (·.text) = some "<eof>" ∧
    Grammar.Profile.logical.Derivation sg (.ref "logical-type-decl") (physicalNames ts.toList.dropLast)

def typeDeclaration (closed : Grammar.Closed sg) (path text : String) : Decidable (TypeDeclaration sg path text) :=
  found _ _ fun ts =>
    letI := Grammar.Profile.logical.derivation closed "logical-type-decl" (physicalNames ts.toList.dropLast)
    inferInstanceAs (Decidable (_ ∧ _))

end ViveProofs.CoreSyntax.Composition
