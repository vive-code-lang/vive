-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Inference.Queue
import ViveProofs.Text.Suffix

/-! The physical type graph has two kinds of directed rule. A
    slice read yields its element spelling. Equality links carry
    scalar, host and slice types to the neighboring formal. -/
namespace ViveProofs.CoreSyntax.Layouts.Inference
open Vive.Frontend.Layouts (Graph Job Pending sliceType)
open Std

abbrev Slice := Text.Enclosed "slice<" '>'

theorem slice_iff (ty : String) : sliceType ty ↔ ∃ elem, Slice ty elem :=
  Text.enclosed_iff ty "slice<" '>' (by decide)

theorem sliced (start : sliceType ty) : Slice ty elem ↔ elem = (ty.drop 6).dropRight 1 := by
  obtain ⟨part,h⟩ := (slice_iff _).mp start
  exact ⟨fun e => e.inside.symm,fun e => (e.trans h.inside).symm ▸ h⟩

def Carry (g : Graph) (ty : String) :=
  ty ∈ ["word","owner","bool","str"] ∨ ty ∈ g.hostNames ∨ ∃ t, Slice ty t

theorem carries_iff (g : Graph) (ty : String) : g.carries ty ↔ Carry g ty := by
  simp [Graph.carries,Carry,slice_iff,or_assoc,or_comm,or_left_comm]
  rfl

def Element (g : Graph) (src dst : Job) :=
  dst.1 ∈ g.elements[src.1]?.getD [] ∧ Slice src.2 dst.2

def Equal (g : Graph) (src dst : Job) :=
  Carry g src.2 ∧ dst.1 ∈ g.adjacent[src.1]?.getD [] ∧ dst.2 = src.2

def Flow (g : Graph) (src dst : Job) := Element g src dst ∨ Equal g src dst

private theorem elements (g : Graph) (q : Pending) (src : Job) :
    Change (Element g src) q (if sliceType src.2 then q.offer (g.elements[src.1]?.getD []) ((src.2.drop 6).dropRight 1) else q) := by
  split
  · rename_i yes
    exact (many ..).equiv (by simp only [Element,Offered,sliced yes,iff_self,implies_true])
  · rename_i no
    exact .idle (fun _ h => (no ((slice_iff _).mpr ⟨_,h.2⟩)).elim)

private theorem neighbors (g : Graph) (q : Pending) (src : Job) :
    Change (Equal g src) q (if g.carries src.2 then q.offer (g.adjacent[src.1]?.getD []) src.2 else q) := by
  split
  · rename_i yes
    exact (many ..).equiv (by simp only [Equal,Offered,←carries_iff,yes,true_and,iff_self,implies_true])
  · rename_i no
    exact .idle (fun _ h => (no ((carries_iff ..).mpr h.1)).elim)

theorem propagate (g : Graph) (q : Pending) (src : Job) : Change (Flow g src) q (g.propagate src q) :=
  (elements g q src).seq (neighbors g _ src)

end ViveProofs.CoreSyntax.Layouts.Inference
