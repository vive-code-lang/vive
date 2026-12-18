-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Emissions

/-! A cover and a single derivation of the composite grammar are
    equivalent. Every token stretch has an emission witness for its
    interval after reading source comments. The outer grammar keeps
    the Surface program and declaration sequence exactly as written. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Rules Closed Derives)
open Grammar.Rule (ref many)
open Ebnf (Reference)
open Types (Each)

variable (c : Closed sg) (env : Envelope sg) (r : Reference md) {ctx : Context} {path : String}

include env in
private theorem build {ps : List Interval} (parts : ∀ p ∈ ps, Declaration sg r.rules ctx path p ∨ Trivia path p.text) :
    ∃ out, Each (Emits sg r.rules ctx path) ps out ∧
      Derives (syntaxOf sg) (vocabulary c r ctx path) (many (ref entry)) out.flatten ∧
      ((∃ p ∈ ps, Declaration sg r.rules ctx path p) →
        Derives (syntaxOf sg) (vocabulary c r ctx path) sequence_ out.flatten) := by
  induction ps with
  | nil => exact ⟨[],.nil,.nil,by simp⟩
  | cons hd more ih =>
    obtain ⟨xs,own,tail,occupied⟩ := ih (fun p m => parts p (.tail _ m))
    by_cases src : Declaration sg r.rules ctx path hd
    · obtain ⟨first,origin,head⟩ := src.emits c env r
      have d := nonempty head tail
      exact ⟨first::xs,.cons origin own,erase d,fun _ => d⟩
    · refine ⟨[]::xs,.cons (.trivia ((parts hd (.head _)).resolve_left src)) own,tail,?_⟩
      rintro ⟨p,m,syn⟩
      rcases List.mem_cons.mp m with rfl | inc
      · exact (src syn).elim
      · exact occupied ⟨p,inc,syn⟩

private def Plain (ps : List Interval) :=
  ∃ chunks, Each (Emits sg r.rules ctx path) ps chunks ∧
    Derives (syntaxOf sg) (vocabulary c r ctx path) (ref "program") chunks.flatten

private theorem skips (h : Each (Emits sg r.rules ctx path) ps chunks)
    (no : ∀ p ∈ ps, ¬ Declaration sg r.rules ctx path p) : chunks.flatten = [] := by
  induction h with
  | nil => rfl
  | cons hd _ ih =>
    rw [List.flatten_cons,hd.silent (no _ (.head _)),ih (fun _ m => no _ (.tail _ m))]
    rfl

include env in
private theorem plain_iff : Plain c r (ctx := ctx) (path := path) ps ↔
    Contains path (Declaration sg r.rules ctx path) ps := by
  constructor
  · rintro ⟨chunks,src,term⟩
    constructor
    · exact fun p m => let ⟨_,_,h⟩ := src.left m; h.origin
    · apply Classical.byContradiction
      intro h
      have no := skips r src (fun p m d => h ⟨p,m,d⟩)
      exact env.occupied (nullable (no ▸ term))
  · rintro ⟨ok,first⟩
    obtain ⟨chunks,orig,_,d⟩ := build c env r ok
    exact ⟨_,orig,env.root _ (.ref env.outer (d first))⟩

def Derivation (ps : List Interval) :=
  Plain c r (ctx := ctx) (path := path) ps ∨
    match moduleParts ps with
    | (_,[]) => False
    | (pre,hd::rest) => ∃ left ts right, Each (Emits sg r.rules ctx path) pre left ∧
        Lexed sg ctx path hd ts "module-header" ∧ Each (Emits sg r.rules ctx path) rest right ∧
        Derives (syntaxOf sg) (vocabulary c r ctx path) (ref "program")
          (left.flatten ++ (ts.map Sum.inl ++ right.flatten))

include env in
theorem derivation_iff : Derivation c r (ctx := ctx) (path := path) ps ↔ Cover sg r.rules ctx path ps := by
  unfold Derivation Cover
  apply or_congr (plain_iff c env r)
  rcases moduleParts ps with ⟨pre,_|⟨hd,rest⟩⟩
  · rfl
  constructor
  · rintro ⟨left,ts,right,before,lex,after,_⟩
    refine ⟨?_,lexed_iff.mp ⟨ts,lex⟩,?_⟩
    · exact fun p m => let ⟨_,_,h⟩ := before.left m; h.origin
    · exact fun p m => let ⟨_,_,h⟩ := after.left m; h.origin
  · rintro ⟨prefix_,heading,suffix_⟩
    obtain ⟨left,before,first,_⟩ := build c env r prefix_
    obtain ⟨ts,lex⟩ := lexed_iff.mpr heading
    obtain ⟨right,after,last,_⟩ := build c env r suffix_
    refine ⟨left,ts,right,before,lex,after,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,d,_⟩ := lex
    exact env.named _ (.seq first (.seq (embed (Grammar.Layout.Template.project d) _) last))

def Document (path text : String) (ctx : Context := {}) :=
  ∃ view, Vive.Source.Comments.read path text = .ok view ∧
    Derivation c r (ctx := ctx) (path := path) (intervals (rows view))

include env in
theorem document_iff : Document c r path text ctx ↔ Composed sg r.rules path text ctx :=
  exists_congr fun _ => and_congr Iff.rfl (derivation_iff c env r)

def document (path text : String) (ctx : Context := {}) : Decidable (Document c r path text ctx) :=
  letI : Decidable (Composed sg r.rules path text ctx) := found _ _ (fun view => joined c r path view ctx)
  decidable_of_iff _ (document_iff c env r).symm

end ViveProofs.CoreSyntax.Composition
