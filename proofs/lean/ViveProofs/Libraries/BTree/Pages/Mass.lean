-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Parent

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

def Dense (s : Part) := 4*s.pages.length ≤ s.slots.length

theorem Row.mass (r : Row) (kids : ∀ i, i ≤ r.count → Dense (r.child i)) :
    4*r.pages.length+r.count ≤ r.slots.length := by
  induction r with
  | one c => exact kids 0 (by omega)
  | more c k r ih =>
    have first : Dense c := kids 0 (by omega)
    have tail := ih (fun i low => kids (i+1) (by simp only [count];omega))
    unfold Dense at first
    simp only [slots,count,pages,List.length_append,List.length_cons]
    omega

theorem Live.dense (s : Live w h x) (filled : h ≠ 0 → 4 ≤ w.map x.addr) : Dense x := by
  induction s with
  | gap => exact Nat.le_refl 0
  | @node a h r hdr _ f _ ih =>
    have root : 4 ≤ w.map a := filled (by omega)
    have := hdr.count
    have kids := r.mass (fun i low => ih i low (f i low))
    simp only [Dense,Row.part,List.length_cons]
    omega

theorem Family.mass (r : Family w h s) : 4*s.pages.length+s.count ≤ s.slots.length :=
  s.mass fun i low => (r i low).1.dense (r i low).2

theorem Side.mass (g : Side.active w h s) :
    4*s.pages.length+s.count ≤ s.prev.length ∧ s.prev.length=s.next.length := by
  cases s with
  | empty => exact ⟨by decide,rfl⟩
  | row r k =>
    have := Family.mass g
    constructor <;> simp [Side.pages,Side.count,Side.prev,Side.next] <;> omega

/-- Charge four keys per page outside the current subtree.
    Only the root can have a deficit. -/
def Allowance (w : Indices) (outside : List Nat) (part : Part) (cap : Nat) :=
  4*outside.length+part.slots.length+(4-w.map part.addr) ≤ cap+4

namespace Allowance

theorem root {x : Part} (b : x.slots.length ≤ cap) : Allowance w [] x cap := by
  simp only [Allowance,List.length_nil]
  omega

theorem room {r : Row} (ok : Allowance w outside (r.part a) cap) (b : Block w a h r) :
    20*((outside++(r.part a).pages).length+2) ≤ 20*(cap/4+3) := by
  have := b.kids.mass
  have := b.hdr.count
  simp only [Allowance,Row.part,List.length_cons,List.length_append] at ok ⊢
  omega

theorem descend {c : Window} (b : Block w a (h+1) (c.wrap (.one t)))
    (ok : Allowance w outside ((c.wrap (.one t)).part a) cap) : Allowance w (outside++a::c.rest) t cap := by
  obtain ⟨l,mid,r⟩ := c.family.mp b.kids
  have low : 4 ≤ w.map t.addr := (mid 0 (by omega)).2 (by omega)
  have := Side.mass l
  have := Side.mass r
  have head := b.hdr.count
  simp only [Window.count,Row.count] at head
  simp only [Allowance,Window.rest,Row.part,Window.slots,Row.slots,List.length_append,List.length_cons] at ok ⊢
  omega

end Allowance

end ViveProofs.Libraries.BTree.Pages
