-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Guarded.Expression

/-! A procedure contributes its source equations through its
    parameters, local aliases and return expressions. Recognition
    depends only on the resolved declarations and their contracts. -/

namespace ViveProofs.Inference.Headers.Guarded

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Discovery

inductive Body (s : Schema) (out : Address) : Lexicon → List Stmt → Equation → Prop where
  | nil : Body s out ns [] empty
  | plain (h : PlainBody s ns out xs) : Body s out ns xs (suffix s ns out xs)
  | ret (v : Expression s ns e (some out) ref φ) (tail : Body s out ns xs ψ) :
      Body s out ns (.ret site (some e) :: xs) (both φ ψ)
  | alias (v : Expression s ns e none (some a) φ) (tail : Body s out (bind ns t.text a) xs ψ) :
      Body s out ns (.bind t none e :: xs) (both φ ψ)
  | capture (v : Expression s ns e none (some a) φ) (tail : Body s out (bind ns t.text a) xs ψ) :
      Body s out ns (.capture t e :: xs) (both φ ψ)

theorem Body.interprets (h : Body (schema q) out ns xs φ) (cat : Catalog q) (tag : Tagged q)
    (ref : reference q out = some r) (scope : Scope q vs ns) :
    ∃ cs, Conditional.Body (preparedLanguage q) r vs xs cs ∧ Expresses q cs φ := by
  induction h generalizing vs with
  | nil => exact ⟨_,.nil,Expresses.empty⟩
  | plain h =>
    obtain ⟨_,ok⟩ := h.script cat tag scope
    exact ⟨_,.static ok,Expresses.suffix scope ref⟩
  | ret v _ rest =>
    obtain ⟨_,_,_,term,eq⟩ := v.interprets cat tag scope _ (.here ref)
    obtain ⟨_,tail,sub⟩ := rest scope
    exact ⟨_,.ret term tail,eq.both sub⟩
  | alias v _ rest =>
    obtain ⟨_,_,loc,term,eq⟩ := v.interprets cat tag scope _ .none
    obtain ⟨_,rfl,pos⟩ := loc.found
    obtain ⟨_,tail,sub⟩ := rest (scope.insert pos _)
    exact ⟨_,.alias term tail,eq.both sub⟩
  | capture v _ rest =>
    obtain ⟨_,_,loc,term,eq⟩ := v.interprets cat tag scope _ .none
    obtain ⟨_,rfl,pos⟩ := loc.found
    obtain ⟨_,tail,sub⟩ := rest (scope.insert pos _)
    exact ⟨_,.capture term tail,eq.both sub⟩

inductive Procedure (s : Schema) (d : Decl) : Equation → Prop where
  | absent (h : code d = none ∨ s.plans d.name.text = none) : Procedure s d empty
  | source (src : code d = some body) (header : s.plans d.name.text = some p)
      (stmt : Body s (output d.name.text p) (locals d.name.text p) body.toList φ) : Procedure s d φ

theorem Procedure.interprets (h : Procedure (schema q) d φ) (cat : Catalog q) (tag : Tagged q) :
    ∃ cs, Conditional.Procedure (preparedLanguage q) d cs ∧ Expresses q cs φ := by
  unfold Conditional.Procedure
  cases h with
  | absent h =>
    refine ⟨[],?_,Expresses.empty⟩
    cases part : participant (preparedLanguage q) d with
    | none => rfl
    | some pair =>
      obtain ⟨xs,f⟩ := pair
      obtain ⟨src,hit⟩ := (participant_iff ..).mp part
      simp [schema,index,src,hit] at h
  | source src header body =>
    obtain ⟨f,hit,rfl⟩ := Option.map_eq_some.mp header
    rw [(participant_iff ..).mpr ⟨src,hit⟩]
    exact body.interprets cat tag (output_slot hit) (initial_scope hit)

def Recognized (s : Schema) (ds : Array Decl) (eqs : Equations) := ∀ d ∈ ds, Procedure s d (eqs d)

theorem Recognized.profile (h : Recognized (schema q) ds eqs) (cat : Catalog q) (tag : Tagged q) :
    ∃ cs, Conditional.Profile q ds cs ∧ Describes q ds cs eqs := by
  classical
  have each (d : Decl) : ∃ cs, d ∈ ds → Conditional.Procedure (preparedLanguage q) d cs ∧ Expresses q cs (eqs d) := by
    by_cases mem : d ∈ ds
    · obtain ⟨cs,both_⟩ := (h d mem).interprets cat tag
      exact ⟨cs,fun _ => both_⟩
    · exact ⟨[],fun seen => (mem seen).elim⟩
  exact ⟨fun d => (each d).choose,⟨cat.headers,fun d m => ((each d).choose_spec m).1⟩,
    fun d m => ((each d).choose_spec m).2⟩

theorem Recognized.observed (h : Recognized (schema q) ds eqs) (cat : Catalog q) (tag : Tagged q)
    (model : Compatible (schema q) ds eqs) (ref : reference q a = some i) :
    reported (PrivateInputs.discover q ds) i = some ty ↔ Determines (schema q) ds eqs a ty := by
  obtain ⟨cs,profile,laws⟩ := h.profile cat tag
  have pair := laws.correspond cat
  have raw_ := Conditional.inferred_iff profile cat.frame.valid.bounded (pair.exists_iff.mpr model) (cat.slot_bound ref) ty
  exact raw_.trans (pair.forces ref ty)

end ViveProofs.Inference.Headers.Guarded
