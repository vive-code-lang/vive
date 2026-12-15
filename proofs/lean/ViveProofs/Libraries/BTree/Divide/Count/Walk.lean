-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Count.Side

namespace ViveProofs.Libraries.BTree.Divide.Count

open Vive.Core Reference Library IndexedSort Pages
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Entry.Needle v}

def Loop (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Entry.Needle v) (h : Nat) :=
  ∀ (r : Row) (a lo : Nat) (up : Bool), Block v.nodes a h r → Binds v.toStore lo r.slots →
    v.root ∉ r.pages → (a=v.root → lo=0 ∧ r.slots.length=v.n) → lo≤x.place ∧ x.place≤lo+r.slots.length →
    Runs p pol q m x 13 (active x (border v lo r up) up a)

private theorem resume (g : Layout p q v.projection) (next : Loop p pol q m x h) (b : Block v.nodes a (h+1) r)
    (keys : Binds v.toStore lo r.slots) (off : v.root∉r.pages) (low : i≤r.count) (span : within x lo r i) :
    Runs p pol q m x 45 (continue_ x (below v r lo i up) up a i) := by
  obtain ⟨t,eq,kid⟩ := (b.kids i low).1.unpack
  have slots : (r.child i).slots=t.slots := congrArg Part.slots eq
  have miss : v.root ∉ (r.child i).pages := fun hit => off (r.member _ hit)
  rw [eq] at miss
  have root : (r.child i).addr≠v.root := fun x => miss (by simp [Row.part,x])
  have rest : v.root∉t.pages := fun hit => miss (List.mem_cons_of_mem _ hit)
  have end_ : lo+r.start i+t.slots.length=lo+r.stop i := by rw [←slots,Nat.add_assoc];rfl
  have child := next t (r.child i).addr (lo+r.start i) up kid (slots ▸ keys.child low) rest
    (fun yes => (root yes).elim) (by rw [end_];exact span)
  have count : border v (lo+r.start i) t up=below v r lo i up := by unfold border below;rw [end_]
  rw [count] at child
  have := b.hdr.size
  have := b.hdr.bound
  intro frame
  refine At.bin (g.body.site 45) (add (a+10) i) rfl ?_
  refine v.load (g.body.site 46) (i:=a+10+i) (by omega) (b.read.child i low (by omega)) rfl rfl ?_
  refine At.jump (g.body.site 47) ?_
  exact At.rebase child rfl

theorem walk (g : Layout p q v.projection) (x : Entry.Needle v) (fit : v.root<UInt64.size) (live : v.n≠0) :
    Loop p pol q m x h := by
  induction h with
  | zero =>
    intro r a lo up b order _ whole range
    refine scan g b order range fun i low span => direction g b low fit whole ?_
    intro side
    exact visit g b live low span order.bound (by omega)
  | succ h next =>
    intro r a lo up b order off whole range
    refine scan g b order range fun i low span => direction g b low fit whole ?_
    intro side
    exact visit g b live low span order.bound (fun _ => runEdges g b low order.bound (resume g next b order off low span))

end ViveProofs.Libraries.BTree.Divide.Count
