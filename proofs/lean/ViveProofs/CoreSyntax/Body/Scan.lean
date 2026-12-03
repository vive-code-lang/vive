-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.ReadStep

/-! Authored labels in a sequence of physical lines. Project the source
    identifiers out of the working label list. Reading another line
    records its address once, in reverse declaration order. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Core
open Vive.Frontend.Body
open Grammar.Lexical (name_iff)

def visible (labels : List Address) := labels.filter fun addr => Vive.Identifier.valid addr.1 true

def names (lines : List Line) := lines.filterMap writtenLabel

abbrev scan resolve records fields (r : Reader) (lines : List Line) := lines.foldlM (step resolve records fields) r

@[simp] theorem visible_reverse (labels : List Address) : visible labels.reverse = (visible labels).reverse :=
  List.filter_reverse

theorem visible_iff : addr ∈ visible labels ↔ addr ∈ labels ∧ Header.Name addr.1 := by
  rw [visible,List.mem_filter,name_iff _ true]

theorem Expansion.visible (e : Expansion p q) : Body.visible q.labels = Body.visible p.labels := by
  obtain ⟨xs,eq,hidden⟩ := e.labels
  have no : Body.visible xs = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro addr h visible_
    exact (hidden addr h).1.private_ ((name_iff _ true).mp visible_)
  rw [eq, Body.visible, List.filter_append, ← Body.visible, no, List.nil_append]
  rfl

theorem Progress.labels (h : Progress p seen label q next) :
    visible q.labels = label.toList.map (·,p.body.size) ++ visible p.labels := by
  rw [h.emitted.visible]
  cases label with
  | none => rfl
  | some n =>
    have valid := (name_iff n true).mpr (h.valid n rfl).1
    simp [setLabel,visible,valid]

theorem Progress.code (h : Progress p seen label q next) : p.body.toList <+: q.body.toList := by
  simpa only [setLabel_body] using h.emitted.code

theorem Progress.header (h : Progress p seen label q next) : Body.header q = Body.header p := by
  simpa only [setLabel_header] using h.emitted.header

/-- Each list here counts source labels, including labels on standalone lines. -/
structure Scanned (r : Reader) (lines : List Line) (out : Reader) : Prop where
  header : Body.header out.proc = Body.header r.proc
  code : r.proc.body.toList <+: out.proc.body.toList
  kept : ∀ addr ∈ visible r.proc.labels, addr ∈ visible out.proc.labels
  order : (visible out.proc.labels).map Prod.fst = (names lines).reverse ++ (visible r.proc.labels).map Prod.fst
  unique : (names lines).Nodup
  fresh : ∀ n ∈ names lines, r.sourceLabels.contains n = false

theorem scanned (h : scan resolve records fields r lines = .ok out) : Scanned r lines out := by
  induction lines generalizing r with
  | nil =>
    cases h
    exact ⟨rfl,List.prefix_rfl,by simp,rfl,by simp [names],by simp [names]⟩
  | cons ln rest ih =>
    unfold scan at h
    rw [List.foldlM_cons] at h
    obtain ⟨mid,s,t⟩ := Result.bind_ok h
    have read := step_progress s
    have tail := ih t
    refine ⟨tail.header.trans read.header, read.code.trans tail.code, ?_, ?_, ?_, ?_⟩
    · intro addr mem
      apply tail.kept
      rw [read.labels]
      exact List.mem_append_right _ mem
    · rw [tail.order,read.labels]
      cases here : writtenLabel ln <;> simp [names,here,List.append_assoc]
    · have new := tail.fresh
      rw [read.index] at new
      cases here : writtenLabel ln with
      | none => simpa [names,here] using tail.unique
      | some n =>
        rw [here,addName] at new
        have no : n ∉ names rest := by
          intro mem
          have := new _ mem
          simp at this
        simpa [names,here] using List.nodup_cons.mpr ⟨no, tail.unique⟩
    · have new := tail.fresh
      rw [read.index] at new
      cases here : writtenLabel ln with
      | none => simpa [names,here,addName] using new
      | some n =>
        have start := (read.valid n here).2
        rw [here,addName] at new
        simp only [names,List.filterMap_cons,here,List.forall_mem_cons]
        refine ⟨start,?_⟩
        intro y mem
        have invisible := new y mem
        rw [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at invisible
        exact invisible.2

end ViveProofs.CoreSyntax.Body
