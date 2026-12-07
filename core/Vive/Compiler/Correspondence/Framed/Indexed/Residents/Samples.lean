-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Samples
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Selection
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Traversal

/-! Follow the outstanding loans backwards from a copied field.
    For each one the history identifies a distinct source subscript,
    its evaluated position, and the earlier enclosing value. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Residents
open Core Reference
open Frame.Order.Serial (Visit Entry)
variable {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {worker : Entry σ} {at_ : Visit σ} {x : Index}

theorem Step.previous (step : Step p worker.proc x finish src row dst leaf)
    (element_ : element ty = some row) (width : Width worker) (now : at_.here p policy oracle worker finish) :
    ∃ old pos raw v, (Sample.mk x old pos).actual p policy oracle worker ∧ Visit.Before p.graph policy oracle old at_ ∧
      liveAt old.slots src = .ok raw ∧ Picks p.graph.records worker.proc.decl.layoutSite ty (material raw) (pos.toNat,x.fields) leaf v ∧
      liveAt at_.slots dst = .ok (.reference v) := by
  cases step with
  | whole empty cell =>
    obtain ⟨old,v,here,link,⟨raw,n,source,index,value⟩,end_⟩ := Held.previous cell.toHeld width now
    refine ⟨old,n,raw,v,⟨here,index⟩,link,source,⟨_,v,element_,value,?_⟩,end_⟩
    rw [empty]
    exact ⟨[],.root,rfl⟩
  | part layout cell field =>
    obtain ⟨mid,v,selected,held,read,end_⟩ := field.previous width now
    obtain ⟨old,_,here,link,⟨raw,n,source,index,value⟩,owner⟩ := Held.previous cell.toHeld width selected
    exact ⟨old,n,raw,v,⟨here,index⟩,link.trans held,source,⟨_,_,element_,value,layout.selected owner read⟩,end_⟩

structure Selection (σ : Type) where
  first : Sample σ
  rest : List (Sample σ)
  raw : Reference.Value

def Selection.samples (s : Selection σ) := s.first::s.rest
def Selection.keys (s : Selection σ) := s.samples.map Sample.step

structure Resolved (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ) (worker : Entry σ)
    (v : Selection σ) (ty : Ty) (src : Nat) (first : Index) (rest : List Index) (leaf : Ty) (item : Reference.Value)
    (result : Visit σ) : Prop where
  head : v.first.input = first
  tail_ : v.rest.map Sample.input = rest
  occurred : Samples p policy oracle worker v.samples
  before : Visit.Before p.graph policy oracle v.first.visit result
  parent : liveAt v.first.visit.slots src = .ok v.raw
  value : Selects p.graph.records worker.proc.decl.layoutSite ty (material v.raw) v.keys leaf item

theorem Resolved.here {v : Selection σ} (path : Resolved p policy oracle worker v ty src first rest leaf item result) :
    v.first.visit.here p policy oracle worker first.value.ready := by
  rw [←path.head]
  exact path.occurred.head.1

theorem Route.read (loc : Route p worker.proc stop leaf cp ty src first rest) (width : Width worker)
    (now : at_.here p policy oracle worker stop) (item_ : readPlace at_.slots cp.src cp.path = .ok item) :
    ∃ v, Resolved p policy oracle worker v ty src first rest leaf item at_ := by
  induction loc with
  | last ty cell layout =>
    obtain ⟨old,_,here,link,⟨raw,n,source,index,value⟩,owner⟩ := Held.previous cell.toHeld width now
    exact ⟨⟨⟨_,old,n⟩,[],raw⟩,rfl,rfl,Samples.one ⟨here,index⟩,link,source,
      .step ⟨_,_,ty,value,layout.selected owner item_⟩ .done⟩
  | more ty step _ ih =>
    obtain ⟨tail_,seen⟩ := ih
    obtain ⟨old,n,raw,v,visited,orders,src,pick,slot⟩ := step.previous ty width seen.here
    have inputs := seen.value
    rw [Except.ok.inj (seen.parent.symm.trans slot)] at inputs
    refine ⟨⟨⟨_,old,n⟩,tail_.samples,raw⟩,rfl,?_,seen.occurred.add visited orders,orders.trans seen.before,src,.step pick inputs⟩
    simp [Selection.samples,seen.head,seen.tail_]

end Vive.Compiler.Correspondence.Framed.Indexed.Residents
