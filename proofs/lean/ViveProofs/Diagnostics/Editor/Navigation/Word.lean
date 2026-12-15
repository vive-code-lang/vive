-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Row
import ViveProofs.Parser.Operands.Rendering

/-! A qualified name or place path is recovered from the original source scalars at the cursor. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Vive.Surface (Token)

private theorem beforeColumn (r : Position.Row text line ts) (lt : i < j) (bound : j < ts.size) :
    ts[i].column < ts[j].column := by
  obtain ⟨⟨t⟩,a⟩ := r.source _ (Array.getElem_mem (show i < ts.size by omega))
  obtain ⟨_,b⟩ := r.source _ (Array.getElem_mem bound)
  have h : Position.Before ts[i] ts[j] :=
    List.pairwise_iff_getElem.mp r.sorted i j (by simp;omega) (by simpa) lt
  have ne := t.nonempty
  unfold Position.Before Position.Ahead at h
  omega

private theorem index_of (r : Position.Row text line ts) (bound : n < ts.size) :
    Vive.Analysis.partitionPoint ts (·.column < ts[n].column) = n := by
  apply Vive.Analysis.partitionPoint_eq (by omega)
  intro i inside
  simp only [decide_eq_true_eq]
  refine ⟨fun h => ?_, fun h => beforeColumn r h bound⟩
  rcases Nat.lt_trichotomy i n with lt | rfl | gt
  · exact lt
  · omega
  · have := beforeColumn r gt inside
    omega

/-- A maximal chain of name-dot pairs, possibly starting with
    the dot after an indexed or call receiver. -/
inductive Prefix (ts : Array Token) : Nat → Nat → Prop where
  | root (stop : n = 0 ∨ ts[n-1]!.text ≠ ".") : Prefix ts n n
  | suffix (dot : ts[n]!.text = ".") (stop : n = 0 ∨ ¬ nameToken ts[n-1]!) : Prefix ts n (n+1)
  | more (prior : Prefix ts j n) (name : nameToken ts[n]!) (dot : ts[n+1]!.text = ".") : Prefix ts j (n+2)

theorem Prefix.bound (q : Prefix ts j n) : j ≤ n := by induction q <;> omega

private theorem maximal (ts : Array Token) (n : Nat) : Prefix ts (pathStart ts n) n := by
  fun_induction pathStart ts n <;> rw [pathStart.eq_def] <;> try simp_all
  · exact .root (by simp)
  · exact .root (by simp_all)
  · exact .suffix (by assumption) (by simp)
  · exact .more (by assumption) (by assumption) (by assumption)
  · exact .suffix (by assumption) (by simp_all)

/-- Read the source token and its complete prefix from an ordered row. -/
def Qualified (text : String) (ts : Array Token) (t : Token) (name : String × Lean.Lsp.Position) :=
  ∃ j n, ts[n]? = some t ∧ Prefix ts j n ∧ ∃ first : Position.Spelling text ts[j]!,
    name = (Parser.Operands.render ((ts.extract j n).toList ++ [t]),first.area.start)

theorem before_exact (d : Document) (origin : d = Document.parse path text) (positive : 0 < line)
    (hit : t ∈ d.row line) : Qualified text (d.row line) t (d.nameAt t) := by
  subst d
  let doc := Document.parse path text
  let ts := doc.row line
  have r : Position.Row text line ts := Position.parsed path text line positive
  obtain ⟨n,hn,rfl⟩ := Array.getElem_of_mem hit
  have here := (r.source _ (Array.getElem_mem hn)).2
  let j := pathStart ts n
  have chain : Prefix ts j n := maximal ts n
  have bound : j < ts.size := Nat.lt_of_le_of_lt chain.bound hn
  obtain ⟨⟨first⟩,_⟩ := r.source _ (show ts[j]! ∈ ts by rw [getElem!_pos ts j bound]; exact Array.getElem_mem bound)
  have start : doc.start ts[j]! = first.area.start := congrArg (·.start) first.span
  refine ⟨j,n,getElem?_pos ts n hn,chain,first,?_⟩
  simp only [Parser.Operands.render,String.join,List.foldl_map,List.foldl_append,List.foldl_cons,
    List.foldl_nil,Vive.Surface.Frame.symbolText]
  unfold Document.nameAt pathName
  rw [here]
  dsimp only
  rw [index_of r hn]
  change ((if j == n then _ else _), doc.start (if j == n then _ else _)) = _
  split
  · rename_i h
    have eq := eq_of_beq h
    simp only [eq,getElem!_pos ts n hn] at start
    simpa [eq] using start
  · rw [Array.foldl_eq_foldlM,Array.foldlM_start_stop,←Array.foldl_eq_foldlM,←Array.foldl_toList]
    exact congrArg (fun v => (_,v)) start

end Navigation

end ViveProofs.Diagnostics.Editor
