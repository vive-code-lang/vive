-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Postorder.Traversal
import Vive.Analysis.Reachable

namespace Vive.Analysis.Postorder

variable {α : Type} {next : α → Except String (List α)}

namespace Visit

theorem keeps (v : Visit next path todo done c out d) : done ⊆ out := by
  induction v with
  | finish => exact fun _ h => h
  | reuse _ _ ih | cycle _ _ _ ih => exact ih
  | expand _ _ _ _ _ below later => exact fun _ h => later (List.mem_append_left _ (below h))

theorem avoids (v : Visit next path todo done c out d) (mem : t ∈ path) (fresh : t ∉ done) : t ∉ out := by
  induction v with
  | finish => exact fresh
  | reuse _ _ ih | cycle _ _ _ ih => exact ih mem fresh
  | expand _ outside _ _ _ below later =>
    have absent := below (List.mem_cons_of_mem _ mem) fresh
    apply later mem
    simp only [List.mem_append,List.mem_singleton,absent,false_or]
    exact fun same => outside (same ▸ mem)

theorem distinct (v : Visit next path todo done c out d) (nd : done.Nodup) : out.Nodup := by
  induction v with
  | finish => exact nd
  | reuse _ _ ih | cycle _ _ _ ih => exact ih nd
  | expand fresh _ _ tree _ below later =>
    have absent := tree.avoids List.mem_cons_self fresh
    apply later
    apply List.pairwise_append.mpr
    refine ⟨below nd,by simp,?_⟩
    simp only [List.mem_singleton,forall_eq]
    exact fun _ h eq => absent (eq ▸ h)

theorem covers (v : Visit next path todo done c out d) (start : x ∈ todo) : x ∈ out ∨ x ∈ path := by
  induction v with
  | finish => simp at start
  | reuse known tail ih =>
    rcases List.mem_cons.mp start with rfl|h
    · exact .inl (tail.keeps known)
    · exact ih h
  | cycle _ mem _ ih =>
    rcases List.mem_cons.mp start with rfl|h
    · exact .inr mem
    · exact ih h
  | expand _ _ _ _ tail _ ih =>
    rcases List.mem_cons.mp start with rfl|h
    · exact .inl (tail.keeps (by simp))
    · exact ih h

theorem resolves (v : Visit next path todo done c out d) (h : x ∈ out) :
    x ∈ done ∨ ∃ ys, next x = .ok ys ∧ ∀ y ∈ ys, y ∈ out ∨ y ∈ path := by
  induction v with
  | finish => exact .inl h
  | reuse _ _ ih | cycle _ _ _ ih => exact ih h
  | @expand _ root path _ _ mid _ _ out _ _ _ lookup tree tail below later =>
    have lift (y : α) (hy : y ∈ mid ∨ y ∈ root::path) : y ∈ out ∨ y ∈ path := by
      rcases hy with hy | hy
      · exact .inl (tail.keeps (List.mem_append_left _ hy))
      rcases List.mem_cons.mp hy with rfl|hy
      · exact .inl (tail.keeps (by simp))
      · exact .inr hy
    rcases later h with prev|h
    · rcases List.mem_append.mp prev with h | h
      · rcases below h with before | ⟨ys,look,inside⟩
        · exact .inl before
        · exact .inr ⟨ys,look,fun a ha => lift a (inside a ha)⟩
      · cases List.mem_singleton.mp h
        exact .inr ⟨_,lookup,fun a ha => lift a (tree.covers ha)⟩
    · exact .inr h

theorem origins (v : Visit next path todo done c out d) (seeds : ∀ x ∈ todo, Reachable.Reach roots next x)
    (prior : ∀ x ∈ done, Reachable.Reach roots next x) : ∀ x ∈ out, Reachable.Reach roots next x := by
  induction v with
  | finish => exact prior
  | reuse _ _ ih | cycle _ _ _ ih => exact ih (fun x hx => seeds x (List.mem_cons_of_mem _ hx)) prior
  | expand _ _ lookup _ _ below later =>
    have root := seeds _ List.mem_cons_self
    have more := below (fun x hx => .step root lookup hx) prior
    apply later (fun x hx => seeds x (List.mem_cons_of_mem _ hx))
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · exact more t ht
    · cases List.mem_singleton.mp ht; exact root

end Visit

def Closed (next : α → Except String (List α)) (ts : List α) :=
  ∀ x ∈ ts, ∃ ys, next x = .ok ys ∧ ys ⊆ ts

def Finite (roots : List α) (next : α → Except String (List α)) :=
  ∃ ts, roots ⊆ ts ∧ Closed next ts

theorem Visit.result (v : Visit next [] roots [] false out d) :
    out.Nodup ∧ (∀ x, x ∈ out ↔ Reachable.Reach roots next x) ∧ Closed next out := by
  have closed : Closed next out := by
    intro x hx
    obtain ⟨ys,lookup,targets⟩ := (v.resolves hx).resolve_left (by simp)
    exact ⟨ys,lookup,fun _ hy => (targets _ hy).resolve_right (by simp)⟩
  refine ⟨v.distinct (by simp),?_,closed⟩
  intro t
  refine ⟨v.origins (fun _ h => .root h) (by simp) t,fun h => ?_⟩
  induction h with
  | root r => exact (v.covers r).resolve_right (by simp)
  | step _ lookup mem ih =>
    obtain ⟨_,look,inside⟩ := closed _ ih
    cases Except.ok.inj (lookup.symm.trans look)
    exact inside mem

variable [BEq α] [LawfulBEq α]

private def Covers (ts path done unseen : List α) :=
  ∀ x ∈ ts, x ∈ path ∨ x ∈ done ∨ x ∈ unseen

private theorem solve (closed : Closed next ts) (unseen path todo done : List α) (c : Bool)
    (covers : Covers ts path done unseen) (seeds : todo ⊆ ts) : ∃ out d, Visit next path todo done c out d := by
  cases eq : todo with
  | nil => exact ⟨_,_,.finish⟩
  | cons x tail =>
    rw [eq] at seeds
    have later : tail ⊆ ts := fun _ h => seeds (List.mem_cons_of_mem x h)
    by_cases seen : x ∈ done
    · obtain ⟨out,d,run⟩ := solve closed unseen path tail done c covers later
      exact ⟨out,d,.reuse seen run⟩
    by_cases loop : x ∈ path
    · obtain ⟨out,d,run⟩ := solve closed unseen path tail done true covers later
      exact ⟨out,d,.cycle seen loop run⟩
    have seed := seeds List.mem_cons_self
    have mem := ((covers x seed).resolve_left loop).resolve_left seen
    have fewer : (unseen.erase x).length < unseen.length := by
      rw [List.length_erase_of_mem mem]
      have := List.length_pos_of_mem mem
      omega
    have rest : Covers ts (x::path) done (unseen.erase x) := by
      intro y m
      by_cases same : y = x
      · exact .inl (by simp [same])
      simpa [List.mem_erase_of_ne same,same] using covers y m
    obtain ⟨children,ok,inside⟩ := closed x seed
    obtain ⟨mid,e,tree⟩ := solve closed (unseen.erase x) (x::path) children done c rest inside
    have after : Covers ts path (mid++[x]) (unseen.erase x) := by
      intro y m
      rcases rest y m with ancestor|before|remaining
      · rcases List.mem_cons.mp ancestor with rfl|h
        · exact .inr (.inl (by simp))
        · exact .inl h
      · exact .inr (.inl (List.mem_append_left _ (tree.keeps before)))
      · exact .inr (.inr remaining)
    obtain ⟨out,d,visit⟩ := solve closed (unseen.erase x) path tail (mid++[x]) e after later
    exact ⟨out,d,.expand seen loop ok tree visit⟩
termination_by (unseen.length,todo.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp [eq])
  · exact Prod.Lex.right _ (by simp [eq])
  · exact Prod.Lex.left _ _ fewer
  · exact Prod.Lex.left _ _ fewer

variable [Hashable α]

theorem inventory (ok : ofRoots roots next = .ok (out,d)) :
    out.Nodup ∧ (∀ x, x ∈ out ↔ Reachable.Reach roots next x) ∧ Closed next out :=
  (ofRoots_visit ok).result

theorem admits : (∃ out d, ofRoots roots next = .ok (out,d)) ↔ Finite roots next := by
  constructor
  · rintro ⟨ts,_,ok⟩
    obtain ⟨_,all,closed⟩ := inventory ok
    exact ⟨ts,fun _ m => (all _).mpr (.root m),closed⟩
  · rintro ⟨ts,seed,closed⟩
    obtain ⟨out,d,v⟩ := solve closed ts [] roots [] false (fun _ m => .inr (.inr m)) seed
    exact ⟨out,d,ofRoots_iff.mpr v⟩

end Vive.Analysis.Postorder
