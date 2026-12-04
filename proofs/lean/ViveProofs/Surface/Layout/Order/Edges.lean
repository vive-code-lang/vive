-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Layout.Values

/-! Each by-value occurrence contributes one outgoing dependency and
    one entry in its child’s reverse adjacency list. -/
namespace ViveProofs.Surface.Layout.Order
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values

def Vertex (types : TypeEnv) (k : String) := k ∈ types.records ∨ k ∈ types.sums

@[simp] theorem vertex (types) : k ∈ names types ↔ Vertex types k := by
  simp [names,Vertex]

def allowed (e : TypeEnv) (ty : Ty) := aggregate e ty || e.isScalar ty || e.isResource ty

def targets (e : TypeEnv) (ts : List Ty) := (ts.filter (aggregate e)).map Ty.spelling

def deps (e : TypeEnv) (k : String) := targets e (children e k).toList

def Valid (e : TypeEnv) (k : String) := ∀ ty ∈ (children e k).toList, allowed e ty

def count (ps : Parents) (child parent : String) := (ps.getD child []).count parent

private theorem count_add (k n : String) (ps : Parents) (v y) :
    count (ps.alter k (fun ns => some (n :: ns.getD []))) v y =
      count ps v y + if k = v ∧ n = y then 1 else 0 := by
  unfold count
  rw [Std.HashMap.getD_alter]
  by_cases h : k = v
  · subst k
    simp [List.count_cons,Std.HashMap.getD_eq_getD_getElem?]
  · simp [h]

structure Edges (e : TypeEnv) (n : String) (ts : List Ty) (before after : Parents × Nat) : Prop where
  allowed : ∀ ty ∈ ts, allowed e ty
  size : after.2 = before.2 + (targets e ts).length
  counts : ∀ v y, count after.1 v y = count before.1 v y + if n = y then (targets e ts).count v else 0

theorem edges {ts : List Ty} (ok : ts.foldlM (edge e n) start = .ok out) : Edges e n ts start out := by
  induction ts generalizing start with
  | nil => cases Except.ok.inj ok; exact ⟨by simp,by simp [targets],by simp [targets]⟩
  | cons t ts ih =>
    rw [List.foldlM_cons,edge] at ok
    by_cases need : aggregate e t
    · rw [if_pos need] at ok
      obtain ⟨rest,num,links⟩ := ih ok
      constructor
      · exact List.forall_mem_cons.mpr ⟨by simp [allowed,need],rest⟩
      · simp [targets,need] at num ⊢
        omega
      · intro v y
        have link := links v y
        rw [count_add] at link
        by_cases eq : n = y
        · simp [targets,need,eq,List.count_cons] at link ⊢
          omega
        · simpa [eq] using link
    · rw [if_neg need] at ok
      by_cases atom : e.isScalar t || e.isResource t
      · rw [if_pos atom] at ok
        obtain ⟨rest,num,links⟩ := ih ok
        refine ⟨List.forall_mem_cons.mpr ⟨?_,rest⟩,?_,?_⟩
        · simpa [allowed,need] using atom
        · simpa [targets,need] using num
        · simpa [targets,need] using links
      · rw [if_neg atom] at ok
        cases ok

theorem reachable_edges (ts : List Ty) (valid : ∀ t ∈ ts, allowed e t) :
    ∃ out, ts.foldlM (edge e n) start = .ok out := by
  induction ts generalizing start with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    obtain ⟨yes,rest⟩ := List.forall_mem_cons.mp valid
    rw [List.foldlM_cons,edge]
    by_cases need : aggregate e x
    · rw [if_pos need]; exact ih rest
    · have atom : (e.isScalar x || e.isResource x) = true := by simpa [allowed,need] using yes
      rw [if_neg need,if_pos atom]; exact ih rest

theorem declare_ok (h : declare e idx name = .ok done) :
    Valid e name ∧ done.queue = idx.queue.schedule name (deps e name).length ∧
      ∀ v y, count done.parents v y = count idx.parents v y + if name = y then (deps e name).count v else 0 := by
  unfold declare at h
  rw [←Array.foldlM_toList] at h
  cases r : (children e name).toList.foldlM (edge e name) (idx.parents,0) with
  | error _ => rw [r] at h; cases h
  | ok p =>
    obtain ⟨ps,n⟩ := p
    obtain ⟨allowed_,num,links⟩ := edges r
    rw [r] at h
    cases Except.ok.inj h
    exact ⟨allowed_,congrArg (idx.queue.schedule name) (by simpa [deps] using num),links⟩

theorem can_declare (h : Valid e name) (start) : ∃ done, declare e start name = .ok done := by
  obtain ⟨⟨ps,n⟩,ok⟩ := reachable_edges (n := name) (start := (start.parents,0)) _ h
  unfold declare
  rw [←Array.foldlM_toList,ok]
  exact ⟨_,rfl⟩

end ViveProofs.Surface.Layout.Order
