-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Model
import ViveProofs.Libraries.BTree.Append.Bank
import ViveProofs.Libraries.BTree.Into.Reuse.Stock

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort
open Relations (Trees)
open Resident.Stable (Indices)

def args (a b : Arena) := #[some a.object,some b.object]

theorem rebuild (g : Layout p q k) (res spare : Arena) (d : Dense) (room : 40+5*d.n ≤ res.nodes.size)
    (done : ∀ h out stop, (proof : Repack.Built d.toStore res.nodes 20 40 0 d.n h out stop) →
      P true (args (rebuilt res d out stop proof.size) spare) m) :
    Runs p pol q m P 83 (fun s => (base res d s).set 1 (some spare.object)) := by
  obtain ⟨_,_,_,mem,run_,h,out,stop,rfl,rfl,eq,_,built⟩ :=
    Repack.worker (p:=p) (pol:=pol) (m:=m) g.build (d.source res.links)
      res.nodes res.root.toUInt64 res.topNode room res.words
  subst mem
  rw [Dense.params,Dense.params] at run_
  let final_ := rebuilt res d out stop built.size
  intro s
  refine At.write (g.body.site 83) 18 d.n.toUInt64 rfl ?_
  refine At.write (g.body.site 84) 29 1 rfl ?_
  refine At.call g.repack (g.body.site 85) (fun z => ((z.set 12 out.slot).put 15 20).set 16 (reg stop))
    run_ rfl (Resident.restore_three rfl) ?_
  refine Records.pack (g.body.site 87) (Entry.Replace.original final_) rfl ?_
  exact At.finish (g.body.site 88) (args final_ spare) rfl (done h out stop built)

theorem finish {t : Trees} (g : Layout p q t.a.projection) (fit : Room t) (res : Arena) (d : Dense)
    (room : 40+5*d.n ≤ res.nodes.size) (a : Side t.a t.a.n) (b : Side t.b t.b.n)
    (done : ∀ h out stop spare, (proof : Repack.Built d.toStore res.nodes 20 40 0 d.n h out stop) →
      Recycled t.b spare → P true (args (rebuilt res d out stop proof.size) spare) (Into.Empty.dispose t.a m)) :
    Runs p pol q m P 75 (bank res d a b none none) := by
  let mem := Into.Empty.dispose t.a m
  have left : ¬(slice t.a t.a.n).live := Nat.lt_irrefl _
  have right : ¬(slice t.b t.b.n).live := Nat.lt_irrefl _
  obtain ⟨_,release_⟩ := Into.Empty.worker (p:=p) (pol:=pol) (m:=m) g.empty a.consuming
  obtain ⟨_,reset⟩ := Into.Reuse.worker (p:=p) (pol:=pol) (m:=mem) g.recycle fit.right fit.reset b.consuming
  let data := Into.Reuse.model fit.right fit.reset b.consuming right
  let spare := data.model t.b.projection
  have same : spare.object=Into.Reuse.image t.b b.cursor := rfl
  have saved : Recycled t.b spare := ⟨data.valid _,Into.Reuse.available fit.right fit.reset b.consuming right,
    rfl,rfl,Into.Reuse.same t.b,b.consuming.same,b,rfl,same⟩
  simp only [Into.Empty.finish,Into.Empty.result,left,↓reduceIte,decide_false,Bool.not_false] at release_
  simp only [Into.Reuse.result,right,↓reduceIte,decide_false,Bool.not_false,Into.Reuse.out,←same] at reset
  intro s
  refine Records.pack (g.body.site 75) a.fields rfl ?_
  refine At.call g.free (g.body.site 76) (·.set 10 none) release_ rfl (restore_set rfl) ?_
  refine Records.pack (g.body.site 79) b.fields rfl ?_
  refine At.call g.reuse (g.body.site 80) (fun z => (z.set 11 none).set 1 (some spare.object))
    reset rfl (restore_pair rfl) ?_
  exact At.rebase (rebuild g res spare d room (fun h out stop proof => done h out stop spare proof saved)) rfl

end ViveProofs.Libraries.BTree.Append
