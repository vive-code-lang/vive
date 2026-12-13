-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Affine.Bounds
import ViveProofs.Renderer.Views.Mapping.Counter

/-! The next point inherits the operands of every preheader test.
    The current cursor and each immutable origin seed its forms. -/
namespace ViveProofs.Renderer.Views.Affine
open Vive C.Views C.Views.Affine
variable {g : Guard} {vars : Vars} {base s u : Slots} {i : UInt64}

theorem key_get {k : Key} (at_ : k.home vars = some pos) (cell_ : u[pos]? = s[pos]?) :
    k.get vars u = k.get vars s := by
  cases k
  · unfold Key.home at at_
    simp [Key.get,at_,readWord,cell_]
  · unfold Key.home at at_
    simp [Key.get,getView,at_,readView,cell_]

theorem seed_ok (active : Active g vars base count) (stable : Stable g vars base s) (cursor : readWord s pos = some i) :
    Holds (seed vars g pos) base s i := by
  intro k x hit
  unfold seed at hit
  split at hit
  · subst k; cases hit; simpa using cursor
  split at hit
  · rename_i m
    cases hit
    obtain ⟨key,mem,eq⟩ := List.any_eq_true.mp m
    cases key with
    | length _ => contradiction
    | slot p =>
      have loc : word? vars p = some k := beq_iff_eq.mp eq
      obtain ⟨v,q⟩ := active.live _ mem
      have r := (stable _ mem).trans q
      simp only [Key.get,loc,Option.some_bind] at r q
      rwa [original q]
  · contradiction

theorem samePut (key : word? vars p = some k) (seen : readWord s k = some x) :
    putWord vars s p x = some s := by
  unfold readWord at seen
  split at seen
  · rename_i _ hit
    cases seen
    obtain ⟨room,eq⟩ := Array.getElem?_eq_some_iff.mp hit
    rw [Paint.storeSlot key room]
    simp [Paint.slot,Array.setIfInBounds,room,←eq]
  · contradiction

def Plain (b : Block) := b matches .assign .. | .byte .. | .packed ..

theorem plain {a : Action} (h : C.Views.Affine.ordinary a) : Plain (a.block k) := by cases a <;> first | rfl | contradiction

private theorem current {b : Block} (simple : Plain b) (ran : b.eval vars s heap = some (.running f))
    (other : b.output.bind (number? vars) ≠ some j) : f.slots[j]? = s[j]? := by
  have h := (Block.successor ran).2
  generalize f.slots = out at h ⊢
  cases h with
  | same => rfl
  | ref | view => contradiction
  | word known made =>
    obtain ⟨n,where_,rest⟩ := Option.bind_eq_some.mp made
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp rest
    cases Option.some.inj eq
    have ne : n ≠ j := by simpa [known,where_] using other
    simp [ne]

theorem inputs {b : Block} (simple : Plain b) (ran : b.eval vars s heap = some (.running f))
    (stay : untouched g vars b) : Stable g vars s f.slots := by
  intro key mem
  obtain ⟨found,sep⟩ := stay key mem
  have pos := (Option.some_get found).symm
  exact key_get pos (current simple ran (fun h => sep (h.trans pos.symm)))

theorem revise_ok {b : Block} (simple : Plain b) (ran : b.eval vars s heap = some (.running f))
    (env_ : Holds env base s i) : Holds (revise vars env b) base f.slots i := by
  intro j form hit
  by_cases same : b.output.bind (number? vars) = some j
  · simp only [revise,same,if_true] at hit
    cases b <;> try contradiction
    rename_i p e k
    simp only [] at hit
    split at hit
    · rename_i eq
      have val := integer (analyzed env_ hit)
      simp only [Block.eval,val,Option.some_bind,Option.bind_eq_bind] at ran
      obtain ⟨t,put,done⟩ := Option.bind_eq_some.mp ran
      cases Option.some.inj done
      apply Mapping.Counter.written eq val
      simp [C.Views.Mapping.compute,val,put]
    · contradiction
  · simp only [revise,same,if_false] at hit
    simpa only [readWord,current simple ran same] using env_ _ _ hit

end ViveProofs.Renderer.Views.Affine
