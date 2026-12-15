-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Parts

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)
variable {w u : Indices}

theorem Side.moveFore (s : Side) (x : s.fore w a h)
    (key : ∀ j, j < s.count → u.map (a+1+j) = w.map (a+1+j))
    (edge : ∀ j, j < s.count → h ≠ 0 → u.map (a+10+j) = w.map (a+10+j)) :
    s.fore u a h := by
  cases s with
  | empty => exact True.intro
  | row r k =>
    simp only [count] at key edge
    exact ⟨x.1.moved (fun i lo => key _ (by omega)) (fun i lo => edge _ (by omega)),
      (key r.count (by omega)).trans x.2⟩

theorem Side.moveAft (s : Side) (x : s.aft w a h)
    (key : ∀ j, j < s.count → u.map (b+1+j) = w.map (a+1+j))
    (edge : ∀ j, j < s.count → h ≠ 0 → u.map (b+11+j) = w.map (a+11+j)) :
    s.aft u b h := by
  cases s with
  | empty => exact True.intro
  | row r k =>
    simp only [count] at key edge
    refine ⟨(key 0 (by omega)).trans x.1,x.2.moved ?_ ?_⟩
    · intro i lo
      rw [show b+1+1+i=b+1+(i+1) by omega,show a+1+1+i=a+1+(i+1) by omega,key _ (by omega)]
    exact fun i lo => edge i (by omega)

/-- Reattach a rewritten slice. The left run stays in place.
    The right run moves by the change in separator count. -/
structure Border (w u : Indices) (a h left right old now : Nat) : Prop where
  leftKey : ∀ j, j < left → u.map (a+1+j) = w.map (a+1+j)
  leftEdge : ∀ j, j < left → h ≠ 0 → u.map (a+10+j) = w.map (a+10+j)
  rightKey : ∀ j, j < right → u.map (a+left+now+1+j) = w.map (a+left+old+1+j)
  rightEdge : ∀ j, j < right → h ≠ 0 → u.map (a+left+now+11+j) = w.map (a+left+old+11+j)

theorem Window.replace (c : Window) (x : Read w a h (c.wrap r)) (y : Read u (a+c.left.count) h t)
    (frame : Border w u a h c.left.count c.right.count r.count t.count) : Read u a h (c.wrap t) := by
  obtain ⟨l,_,s⟩ := c.read.mp x
  exact c.read.mpr ⟨Side.moveFore _ l frame.leftKey frame.leftEdge,y,
    Side.moveAft _ s frame.rightKey frame.rightEdge⟩

theorem Border.fixed (keep : Kept w u a) (bound : left+n+right ≤ 9) : Border w u a h left right n n :=
  ⟨fun _ low => keep _ (by omega) (by omega),fun _ low _ => keep _ (by omega) (by omega),
    fun _ low => keep _ (by omega) (by omega),fun _ low _ => keep _ (by omega) (by omega)⟩

theorem Read.fork {l r : Part} (x : h ≠ 0 → w.map (a+10) = l.addr) (k : w.map (a+1)=slot)
    (y : h ≠ 0 → w.map (a+11) = r.addr) : Read w a h (.more l slot (.one r)) :=
  Read.join (l:=.one l) (r:=.one r) (Read.one x) k (Read.one y)

theorem Family.fork (x : Ready w h l) (y : Ready w h r) : Family w h (.more l slot (.one r)) :=
  Family.join (l:=.one l) (r:=.one r) (Family.one x) (Family.one y)

end ViveProofs.Libraries.BTree.Pages
