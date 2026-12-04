-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Early.Effect
import ViveProofs.CoreSyntax.Ebnf.Reference

/-! Exact operand signatures for the five storage operations
    that require primary slice lowering. -/
namespace ViveProofs.CoreSyntax.StorageOp.Early
open Ebnf (Reference Accepts)

inductive Kind where
  | fill | view | exchange | swap | reverse
  deriving DecidableEq

def Kind.verb : Kind → String
  | .fill => "buffer.repeat"
  | .view => "slice.view"
  | .exchange => "slice.exchange"
  | .swap => "slice.swap"
  | .reverse => "slice.reverse"

def Kind.roles : Kind → List Role
  | .fill | .exchange => [.place,.word,.place]
  | .view => [.place,.place]
  | .swap => [.place,.word,.word]
  | .reverse => [.place]

private def table (k : String) :=
  ((sections.flatMap Section.families).filter (·.verbs.contains k)).map (fun f => (f.args,f.extra))

private theorem shapes (k : String) : Form (k::args) ↔ ∃ sig ∈ table k, Fits sig.1 sig.2 args := by
  constructor
  · rintro ⟨s,in_,f,mem,tag,ok⟩
    exact ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨s,in_,mem⟩,List.contains_iff_mem.mpr tag⟩),ok⟩
  · rintro ⟨sig,entry,ok⟩
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp entry
    obtain ⟨site,tag⟩ := List.mem_filter.mp mem
    obtain ⟨s,in_,fn⟩ := List.mem_flatMap.mp site
    exact ⟨s,in_,f,fn,List.contains_iff_mem.mp tag,ok⟩

set_option maxRecDepth 2048 in
private theorem single (k : Kind) : table k.verb = [(k.roles,none)] := by cases k <;> decide

theorem lexical (r : Reference md) (k : Kind) :
    Accepts r.rules (.ref "storage-value") (k.verb::args) ↔ Fits k.roles none args := by
  rw [r.valueRules.form_iff,shapes,single]; simp

set_option maxRecDepth 2048 in
private theorem distinct : ∀ s ∈ sections, ∀ f ∈ s.families, ∀ k ∈ f.verbs, k ∉ calls := by decide

theorem separate (f : Form ws) (edge : List String) : (ws ++ edge).headD "" ∉ calls := by
  obtain ⟨s,m,f,n,h⟩ := f
  cases ws with
  | nil => contradiction
  | cons k _ => exact distinct s m f n k h.1

end ViveProofs.CoreSyntax.StorageOp.Early
