-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Forest.Traversal

/-! A finished forest consists of disjoint layers. Every successor
    of a vertex in one layer belongs to that layer or a tree already
    finished, which occurs later in the returned list. -/
namespace Vive.ControlFlow.Forest

abbrev Trees := List (List Nat)

def Represents (seen : Array Bool) (groups : Trees) := ∀ v, v ∈ groups.flatten ↔ Marked seen v

inductive Ordered (edges : Graph) : Trees → Prop
  | empty : Ordered edges []
  | layer (old : Ordered edges gs)
      (fresh : ∀ v ∈ tree, v ∉ gs.flatten)
      (closed : ∀ v ∈ tree, ∀ w ∈ edges[v]!, w ∈ (tree :: gs).flatten) : Ordered edges (tree :: gs)

def Inside (size : Nat) (roots : List Nat) := ∀ v ∈ roots, v < size

theorem tree (run : walk edges seen [.ofNat root] [] = some (after,order)) (v) :
    v ∈ order ↔ ¬Marked seen v ∧ Marked after v := by
  simpa using (walked run).finished v

private theorem represented (h : Represents seen gs) (run : walk edges seen [.ofNat root] [] = some (after,order)) :
    Represents after (order :: gs) := by
  intro v
  rw [List.flatten_cons,List.mem_append,tree run,h v]
  by_cases e : Marked seen v
  · simp [e,(walked run).kept _ e]
  · simp [e]

private theorem added (h : Represents seen gs) (valid : Ordered edges gs)
    (run : walk edges seen [.ofNat root] [] = some (after,order)) : Ordered edges (order :: gs) := by
  refine .layer valid (fun v m old => ((tree run v).mp m).1 ((h v).mp old)) ?_
  intro v m w next
  obtain ⟨new_,yes⟩ := (tree run v).mp m
  exact ((represented h run) w).mpr ((walked run).children _ new_ yes _ next)

private structure Growth (edges : Graph) (seen : Array Bool) (roots : List Nat) (before after : Trees) : Prop where
  ordered : Ordered edges after
  inside : Inside edges.size after.flatten
  includes : ∀ v, v ∈ before.flatten ∨ v ∈ roots → v ∈ after.flatten
  layers : after.length ≤ roots.length + before.length
  entries : after.flatten.length ≤ before.flatten.length + seen.count false

private theorem growth (ok : gather edges roots seen gs = some result)
    (size : seen.size = edges.size) (h : Represents seen gs) (valid : Ordered edges gs) :
    Growth edges seen roots gs result := by
  induction roots generalizing seen gs with
  | nil =>
    cases Option.some.inj ok
    exact ⟨valid,fun v m => size ▸ index ((h v).mp m),by simp,by simp,by simp⟩
  | cons root roots ih =>
    cases flag : seen[root]? with
    | none => simp [gather,flag] at ok
    | some v =>
      cases v with
      | true =>
        simp [gather,flag] at ok
        obtain ⟨ord,inside,member,len,n⟩ := ih ok size h valid
        refine ⟨ord,inside,?_,by simp only [List.length_cons]; omega,n⟩
        intro i m
        rcases m with old | m
        · exact member _ (.inl old)
        rcases List.mem_cons.mp m with rfl | m
        · exact member _ (.inl ((h _).mpr flag))
        · exact member _ (.inr m)
      | false =>
        cases run : walk edges seen [.ofNat root] [] with
        | none => simp [gather,flag,run,-Int.ofNat_eq_coe] at ok
        | some pair =>
          rcases pair with ⟨after,order⟩
          simp [gather,flag,run,-Int.ofNat_eq_coe] at ok
          have rep := represented h run
          obtain ⟨ord,inside,member,len,n⟩ := ih ok ((walked run).size.trans size) rep (added h valid run)
          have tally := count run
          simp [show leaves [] = 0 from rfl,-Int.ofNat_eq_coe] at tally
          simp only [List.length_cons,List.flatten_cons,List.length_append] at len n
          refine ⟨ord,inside,?_,by simp only [List.length_cons]; omega,by omega⟩
          intro i m
          rcases m with old | m
          · exact member _ (.inl (List.mem_append_right _ old))
          rcases List.mem_cons.mp m with rfl | m
          · exact member _ (.inl ((rep _).mpr ((walked run).entered _ List.mem_cons_self)))
          · exact member _ (.inr m)

structure Partition (edges : Graph) (roots : List Nat) (groups : Trees) : Prop where
  ordered : Ordered edges groups
  inside : Inside edges.size groups.flatten
  covered : roots ⊆ groups.flatten
  layers : groups.length ≤ roots.length
  entries : groups.flatten.length ≤ edges.size

theorem partition (run : finishForest edges roots = some gs) : Partition edges roots gs := by
  have rep : Represents (Array.replicate edges.size false) [] := by
    intro v
    by_cases e : v < edges.size <;> simp [Marked,Array.getElem?_replicate,e]
  obtain ⟨order,inside,included,groups,vertices⟩ := growth run (by simp) rep .empty
  exact ⟨order,inside,fun _ m => included _ (.inr m),by simpa using groups,by simpa using vertices⟩

private theorem fill (valid : Valid edges) (roots : List Nat) (inside : Inside edges.size roots)
    (size : seen.size = edges.size) : (gather edges roots seen gs).isSome := by
  induction roots generalizing seen gs with
  | nil => rfl
  | cons root roots ih =>
    have head := inside _ List.mem_cons_self
    have tail : Inside edges.size roots := fun _ m => inside _ (List.mem_cons_of_mem _ m)
    cases e : seen[root]? with
    | none => have := Array.getElem?_eq_none_iff.mp e; omega
    | some v =>
      cases v with
      | true => simpa [gather,e] using ih (gs := gs) tail size
      | false =>
        have ready : Ready edges.size [.ofNat root] := by simpa [Ready,-Int.ofNat_eq_coe] using head
        obtain ⟨⟨after,tree⟩,run⟩ := Option.isSome_iff_exists.mp (walk_some (done := []) valid size ready)
        simpa [gather,e,run,-Int.ofNat_eq_coe] using ih (gs := tree :: gs) tail ((walked run).size.trans size)

theorem succeeds (valid : Valid edges) (inside : Inside edges.size roots) : (finishForest edges roots).isSome :=
  fill valid roots inside (by simp)

/-- The zero-based position of the first layer containing a vertex. -/
def level (groups : Trees) (v : Nat) :=
  match groups with
  | [] => 0
  | g :: gs => if v ∈ g then 0 else level gs v + 1

theorem level_bound (member : v ∈ gs.flatten) : level gs v < gs.length := by
  induction gs with
  | nil => simp at member
  | cons g gs ih =>
    by_cases own : v ∈ g
    · simp [level,own]
    have old := ih ((List.mem_append.mp member).resolve_left own)
    simpa [level,own]

theorem Ordered.edge (ord : Ordered graph gs) (member : v ∈ gs.flatten) (next : w ∈ graph[v]!) :
    w ∈ gs.flatten ∧ level gs v ≤ level gs w := by
  induction ord with
  | empty => simp at member
  | @layer gs g ord fresh closed ih =>
    by_cases own : v ∈ g
    · exact ⟨closed _ own _ next,by simp [level,own]⟩
    obtain ⟨mem,ok⟩ := ih ((List.mem_append.mp member).resolve_left own)
    have other : w ∉ g := fun h => fresh _ h mem
    exact ⟨List.mem_append_right _ mem,by simpa [level,own,other] using ok⟩

end Vive.ControlFlow.Forest
