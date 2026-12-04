-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Mixed.Namespace
import ViveProofs.Inference.Origins.Mixed.Canonical
import ViveProofs.Inference.Origins.Mixed.Projection

/-! After synthesizing value signatures, local spellings remain distinct. Dotted spellings are reserved for qualified calls. -/
namespace ViveProofs.Inference.Origins.Mixed

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Parser
open ViveProofs.Effects.Link (Documents mixed_names document_labels)
open ViveProofs.Effects.Symbols (Simple)
open ViveProofs.Surface.Rewrite (Paired)

abbrev augmented (g : ModuleGraph) := (Vive.Source.valueCalls g).1
abbrev inventory (xs : List Decl) := Declarations.declaredNames xs

private theorem additions (ds : List Decl) (h : ∀ d ∈ ds, Synthesized g u d) :
    inventory ds = ds.map (·.name.text) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨new_,rest⟩ := List.forall_mem_cons.mp h
    obtain ⟨_,shape,_⟩ := new_.1
    change Declarations.namesOf d ++ inventory ds = d.name.text :: ds.map _
    rw [ih rest]
    simp [Declarations.namesOf,shape,Vive.Surface.Parser.entries]

private theorem different (comp : Companions g) (mem : u ∈ g.modules) (s : Synthesized g u d) :
    d.name.text ∉ inventory u.parsed.declarations.toList := by
  rcases s.2.2 with dot | here
  · exact fun hit => (document_labels (comp u mem) _ hit).2 dot
  · exact Physical.separate comp mem here

private theorem spelling (s : Synthesized g u d) : Label d.name.text := by
  rcases s.2.2 with dot|⟨_,_,_,_,_,_,_,lex⟩
  · exact .inr dot
  · exact .inl (Effects.Symbols.lexical lex)

structure Names (xs : List String) : Prop where
  distinct : xs.Nodup
  spellings : ∀ n ∈ xs, Label n

theorem Added.inventory (h : Added g u v) (comp : Companions g) (mem : u ∈ g.modules) :
    Names (inventory v.parsed.declarations.toList) := by
  obtain ⟨_,_,extra,eq,unique,src⟩ := h
  have doc := comp u mem
  have unfold_ : Mixed.inventory v.parsed.declarations.toList =
      Mixed.inventory u.parsed.declarations.toList ++ extra.map (·.name.text) := by
    rw [←additions extra src,eq]
    exact List.flatMap_append
  rw [unfold_]
  constructor
  · refine List.pairwise_append.mpr ⟨(List.nodup_cons.mp doc.distinct).2,unique,?_⟩
    intro x a _ b eq
    obtain ⟨d,m,rfl⟩ := List.mem_map.mp b
    exact different comp mem (src d m) (eq ▸ a)
  · intro n m
    rcases List.mem_append.mp m with a|b
    · exact .inl (document_labels doc n a)
    · obtain ⟨d,seen,rfl⟩ := List.mem_map.mp b
      exact spelling (src d seen)

theorem owners {xs ys : Array UnitSource} (related : Paired r xs ys)
    (names_ : ∀ a b, r a b → b.parsed.name = a.parsed.name) : Capture.names ys = Capture.names xs := by
  unfold Capture.names
  rw [←Array.toList_map,←Array.toList_map]
  congr 1
  apply Array.ext (by simpa using related.1.symm)
  intro i a b
  simp only [Array.getElem_map]
  rw [names_ _ _ (related.2 i _ _)]

structure Namespace (g : ModuleGraph) : Prop where
  distinct : (Capture.names g.modules).Nodup
  labels : ∀ u ∈ g.modules, Inference.Persistence.Plain u.parsed.name.text ∧ Names (inventory u.parsed.declarations.toList)

theorem augmented_names (docs : Documents g) (comp : Companions g) : Namespace (augmented g) := by
  have pair := projected g
  have names_ := owners pair (fun _ _ h => h.2.1)
  refine ⟨names_.symm ▸ docs.names,?_⟩
  intro v m
  obtain ⟨u,member,ok⟩ := pair.mem_right m
  rw [ok.2.1]
  exact ⟨(mixed_names (comp u member)).path,ok.inventory comp member⟩

end ViveProofs.Inference.Origins.Mixed
