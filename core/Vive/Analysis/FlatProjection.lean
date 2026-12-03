-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flat

/-! Two flat dataflow analyses can be compared on only those facts
    that affect a later observation. Projecting their edges suffices
    to match the projected principal assignments. -/
namespace Vive.Analysis.Flat

structure Projection (α : Type) where
  project : Nat → Option α → Option α
  weaker : ∀ pc x, Fits x (project pc x)

namespace Projection
variable (p : Projection α)

@[simp] theorem empty (pc) : p.project pc none = none := (p.weaker pc none).elim id id

@[simp] theorem twice (pc) (v) : p.project pc (p.project pc v) = p.project pc v := by
  rcases p.weaker pc v with nil | same
  · rw [nil,p.empty]
  rw [same,same]

theorem fits (pc) (h : Fits x y) : Fits (p.project pc x) (p.project pc y) := by
  rcases h with rfl | rfl
  · exact .inl (p.empty pc)
  exact .inr rfl

def point (v : Nat × Option α) := (v.1,p.project v.1 v.2)

def rows (s : AtPC α) : AtPC α := fun pc => (s pc).map (p.project pc)

structure Corresponds (src : Transfer α ι) (before : Array ι) (dst : Transfer α κ) (after : Array κ) : Prop where
  size : before.size = after.size
  edges : ∀ pc x y, p.project pc x = p.project pc y →
    (Flat.edges src before pc x).map p.point = (Flat.edges dst after pc y).map p.point

variable {p}

theorem Corresponds.symm (h : p.Corresponds src before dst after) : p.Corresponds dst after src before :=
  ⟨h.size.symm,fun _ _ _ eq => (h.edges _ _ _ eq.symm).symm⟩

theorem Corresponds.solution (h : p.Corresponds src before dst after) (from_ : Solution src before a) :
    Solution dst after (p.rows a) := by
  constructor
  · intro bound
    obtain ⟨x,hit,ok⟩ := from_.entry (h.size ▸ bound)
    exact ⟨_,by simp [rows,hit],ok.trans (p.weaker 0 x)⟩
  intro pc y hit k out edge
  obtain ⟨x,read,rfl⟩ := Option.map_eq_some'.mp hit
  have peer := h.edges pc x _ (p.twice pc x).symm
  have present := List.mem_map_of_mem (f:=p.point) edge
  rw [←peer] at present
  obtain ⟨⟨j,val⟩,same,both⟩ := List.mem_map.mp present
  obtain ⟨rfl,eq⟩ := Prod.mk.inj both
  obtain ⟨inside,v,got,le⟩ := from_.next pc _ read _ _ same
  refine ⟨h.size ▸ inside,p.project j v,by simp [rows,got],(p.weaker j out).trans ?_⟩
  change p.project j val = p.project j out at eq
  rw [←eq]
  exact p.fits j le

theorem Corresponds.matching (h : p.Corresponds src before dst after)
    (src_ : Principal src before a) (dst_ : Principal dst after b) (bound : pc < after.size) (hit : b pc = some y) :
    ∃ x, a pc = some x ∧ p.project pc x = p.project pc y := by
  obtain ⟨u,here,le⟩ := dst_.2 _ (h.solution src_.1) pc bound y hit
  obtain ⟨x,read,rfl⟩ := Option.map_eq_some'.mp here
  obtain ⟨v,there,ge⟩ := src_.2 _ (h.symm.solution dst_.1) pc (h.size ▸ bound) x read
  simp only [rows,hit] at there
  cases Option.some.inj there
  refine ⟨x,read,?_⟩
  have xy := p.fits pc le
  have yx := p.fits pc ge
  simp only [twice] at xy yx
  rcases xy with nil | eq
  · rcases yx with nil' | eq'
    · exact nil.trans nil'.symm
    exact eq'.symm
  exact eq

end Projection
end Vive.Analysis.Flat
