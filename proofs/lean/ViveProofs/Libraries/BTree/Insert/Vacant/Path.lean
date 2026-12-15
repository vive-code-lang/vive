-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Vacant.Model
import ViveProofs.Libraries.BTree.Insert.Ascend

namespace ViveProofs.Libraries.BTree.Insert.Vacant

open Vive.Core Reference Library IndexedSort Pages
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Entry.Needle v}

def seeking (x : Entry.Needle v) (a i : Nat) (s : Bank) :=
  (((Entry.Find.base x s).set 4 (reg a)).set 5 (reg i)).set 6 none

def missing (x : Entry.Needle v) (t : Part) (h lo : Nat) (m : Memory) : Post :=
  fun b ys after => ∃ a i, b=false ∧ ys=Entry.Find.args x a i none ∧ after=m ∧ Extent v.nodes a ∧
    (v.nodes.map a<9 → ∃ j, x.place=lo+j ∧ Hole v.nodes a i h t j)

theorem walk (g : Entry.Find.Layout p q v.projection) (x : Entry.Needle v) (miss : x.rank=none)
    (b : Block v.nodes a h r) (order : Binds v.toStore lo r.slots) (range : Entry.Window x lo (lo+r.slots.length)) :
    ∀ pos frame, At p pol q 10 6 m (seeking x a pos frame) (missing x (r.part a) (h+1) lo m) := by
  induction h generalizing a lo r with
  | zero =>
    intro pos frame
    obtain ⟨_,i,hit,ran,choice⟩ := Search.scan (pol:=pol) (m:=m) g.inner v.words b order range pos
    refine At.call g.target (g.body.site 6) (fun s => (s.set 5 (reg i)).set 6 (hit.map Value.word)) ran rfl (restore_pair rfl) ?_
    cases choice with
    | found _ hit => rw [miss] at hit;cases hit
    | child low span =>
      have rank := b.kids.flatRank low
      have place := (span.empty (by omega)).2
      have := b.hdr.size
      refine At.bin (g.body.site 8) (add a 10) rfl ?_
      refine v.load (g.body.site 9) (i:=a+10) (by omega) (b.hdr.marker rfl) rfl rfl ?_
      refine At.test (g.body.site 10) true rfl ?_
      exact At.finish (g.body.site 11) (Entry.Find.args x a i none) rfl
        ⟨a,i,rfl,rfl,rfl,b.hdr.toExtent,fun small => ⟨i,by omega,.leaf b low (b.hdr.count ▸ small)⟩⟩
  | succ h next =>
    intro pos frame
    obtain ⟨_,i,hit,ran,choice⟩ := Search.scan (pol:=pol) (m:=m) g.inner v.words b order range pos
    refine At.call g.target (g.body.site 6) (fun s => (s.set 5 (reg i)).set 6 (hit.map Value.word)) ran rfl (restore_pair rfl) ?_
    cases choice with
    | found _ hit => rw [miss] at hit;cases hit
    | child low span =>
      have := b.hdr.size
      have := b.hdr.bound
      refine At.bin (g.body.site 8) (add a 10) rfl ?_
      refine v.load (g.body.site 9) (i:=a+10) (by omega) rfl rfl rfl ?_
      refine testZero (g.body.site 10) (v.nodes.sized _) rfl (fun no => (b.edge (by omega) no).elim) ?_
      intro _
      refine At.bin (g.body.site 12) (add (a+10) i) rfl ?_
      refine v.load (g.body.site 13) (i:=a+10+i) (by omega) (b.read.child i low (by omega)) rfl rfl ?_
      refine At.jump (g.body.site 14) ?_
      let child := r.child i
      obtain ⟨row,eq,kid⟩ := (b.kids i low).1.unpack
      have slots : row.slots=child.slots := congrArg Part.slots eq.symm
      have win : Entry.Window x (lo+r.start i) (lo+r.start i+row.slots.length) := by
        rw [slots,Nat.add_assoc];exact span
      have below := next kid (slots ▸ order.child low) win i
      rw [←eq] at below
      refine (At.rebase below rfl).weaken ?_
      rintro _ _ _ ⟨node,index,rfl,rfl,rfl,area,hole⟩
      refine ⟨node,index,rfl,rfl,rfl,area,fun small => ?_⟩
      obtain ⟨j,place,path⟩ := hole small
      obtain ⟨c,shape,at_⟩ := Window.select r low
      change r=c.wrap (.one child) at shape
      have start : r.start i=c.left.prev.length := by rw [shape,←at_];exact (Prepare.single c child).2.1
      refine ⟨c.left.prev.length+j,by omega,?_⟩
      rw [shape]
      exact .down (shape ▸ b) path

end ViveProofs.Libraries.BTree.Insert.Vacant
