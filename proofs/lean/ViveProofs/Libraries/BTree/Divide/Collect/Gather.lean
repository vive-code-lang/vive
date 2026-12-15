-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Collect.Write

namespace ViveProofs.Libraries.BTree.Divide.Collect

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

private theorem transfer (g : Layout p q) (x : Entry.Needle v) (before : (rest v (high x) i).Kept u)
    (fill : (moving x).Fill (high x) i cells) (lt : i<(moving x).n)
    (more : ∀ out data, (rest v (high x) (i+1)).Kept out → (moving x).Fill (high x) (i+1) data →
      Runs p pol q m P 3 (active x out w l stop (i+1) data)) :
    Runs p pol q m P 4 (active x u w l stop i cells) := by
  have live_ : u.n≠0 := by have n : u.n=v.n-i := before.length;have := (moving x).last;omega
  obtain ⟨_,_,_,stock⟩ := live before.ready live_
  obtain ⟨_,slots⟩ := before.ready.slots
  have indexed : Indexed u := ⟨slots.links,.inr ⟨_,_,stock.toPlaced⟩⟩
  obtain ⟨_,ok,_,mem,ran,out,rfl,eq,proof⟩ := Pop.End.worker (m:=m) (pol:=pol) g.end_ (high x) indexed
  subst mem
  cases proof with
  | empty zero => exact (live_ zero).elim
  | taken take_ =>
    let item := v.pair ((moving x).start+(moving x).pos (high x) i)
    rw [pair x before lt] at ran
    intro s
    refine At.call g.pop (g.body.site 4) (fun b => (b.set 0 (some out.object)).set 17 (some item)) ran
      rfl (restore_pair rfl) ?_
    exact At.rebase (write g x out fill lt (fun data h => more _ data (step before take_) h)) rfl

theorem gather (g : Layout p q) (x : Entry.Needle v) (ready : Insert.Available v)
    (buf : Buffer (moving x) small) (built : Repack.Built (moving x).dense.toStore small.nodes 20 40 0 (moving x).n h w stop) :
    Runs p pol q m (post x small m) 3 (active x v w small.links stop 0 small.cells) := by
  let dst := (moving x).packed w small.links stop (built.size.symm ▸ small.words)
  have same : small.nodes.Same w := ⟨built.id_,built.size⟩
  have valid : Insert.Available dst := (moving x).ready buf same (.refl _) built
  have go : ∀ n i u cells, i+n=(moving x).n → (rest v (high x) i).Kept u →
      (moving x).Fill (high x) i cells → Runs p pol q m (post x small m) 3 (active x u w small.links stop i cells) := by
    intro n
    induction n with
    | zero =>
      intro i u cells num before fill s
      have eq : i=(moving x).n := num
      subst i
      rw [remainder] at before
      rw [fill.done]
      refine At.lt (g.body.site 3) (moving x).fit (moving x).fit rfl rfl (by omega) ?_
      intro _
      refine Records.pack (g.body.site 14) (TakeSlot.parts dst) rfl ?_
      exact At.finish (g.body.site 15) (args x u dst) rfl ⟨u,dst,rfl,rfl,rfl,before,rfl,same,.refl _,valid⟩
    | succ n ih =>
      intro i u cells num before fill s
      have small_ : i<(moving x).n := by omega
      refine At.lt (g.body.site 3) (Nat.lt_trans small_ (moving x).fit) (moving x).fit rfl rfl ?_ (by omega)
      exact fun _ => transfer g x before fill small_ (fun u data => ih (i+1) u data (by omega)) s
  exact go _ 0 v _ (Nat.zero_add _) (whole ready _) (by rw [buf.cells];exact .empty _ _)

end ViveProofs.Libraries.BTree.Divide.Collect
