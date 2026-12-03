-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Extension

/-! An instruction expansion leaves the previous rows in place.
    Each new row carries the address of its originating command.
    Only an explicit fault command emits a fault instruction. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Core
open Vive.Frontend.Body (resolveCall)

def Stamp (src dst : Line) :=
  dst.location = src.location ∧ (dst.words = ["fault"] → src.words = ["fault"])

theorem Stamp.same (r : Line) : Stamp r r := ⟨rfl,id⟩

theorem Stamp.trans (a : Stamp x y) (b : Stamp y z) : Stamp x z :=
  ⟨b.1.trans a.1,fun e => a.2 (b.2 e)⟩

theorem Stamp.source (h : Stamp y z) (prior : Stamp x y) : Stamp x z := prior.trans h

theorem Stamp.generated (site : dst.location = src.location) (word : dst.words ≠ ["fault"]) : Stamp src dst :=
  ⟨site,fun e => (word e).elim⟩

theorem different (w : String) (ne : w ≠ "fault") : w :: rest ≠ ["fault"] :=
  fun eq => ne (List.cons.inj eq).1

theorem resolve_stamp (h : resolveCall resolve params ln target = .ok out) : Stamp ln out := by
  unfold resolveCall at h
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  cases h
  exact ⟨rfl,id⟩

def Writes (src : Line) (before after : Array Line) :=
  ∃ extra, after.toList = before.toList ++ extra ∧ ∀ row ∈ extra, Stamp src row

theorem Writes.code (w : Writes src a b) : a.toList <+: b.toList := by
  obtain ⟨xs,eq,_⟩ := w
  exact ⟨xs,eq.symm⟩

theorem Writes.source (w : Writes y a b) (prior : Stamp x y) : Writes x a b := by
  obtain ⟨xs,eq,h⟩ := w
  exact ⟨xs,eq,fun _ m => prior.trans (h _ m)⟩

theorem Writes.nil (a : Array Line) : Writes r a a := ⟨[],by simp,by simp⟩

theorem Writes.one (site : Stamp src x) : Writes src a (a.push x) := ⟨[x],by simp,by simpa⟩

theorem Writes.trans (x : Writes src a b) (y : Writes src b c) : Writes src a c := by
  obtain ⟨xs,left,one⟩ := x
  obtain ⟨ys,right,two⟩ := y
  exact ⟨xs++ys,by simp [left,right],fun r h => (List.mem_append.mp h).elim (one r) (two r)⟩

theorem Writes.push (w : Writes src a b) (site : Stamp src r) : Writes src a (b.push r) := w.trans (.one site)

theorem Writes.append (sites : ∀ r ∈ (xs : Array Line).toList, Stamp src r) : Writes src a (a++xs) :=
  ⟨xs.toList,by simp,sites⟩

theorem Writes.pair (first : Stamp src x) (second : Stamp src y) : Writes src a (a++#[x,y]) :=
  .append (by simp [first,second])

theorem Writes.get (w : Writes src a b) (found : b[i]? = some r) :
    a[i]? = some r ∨ a.size ≤ i ∧ Stamp src r := by
  obtain ⟨xs,eq,origin⟩ := w
  have hit : b.toList[i]? = some r := by simpa using found
  rw [eq] at hit
  by_cases before : i < a.toList.length
  · rw [List.getElem?_append_left before] at hit
    exact .inl (by simpa using hit)
  · have after : a.toList.length ≤ i := by omega
    rw [List.getElem?_append_right after] at hit
    exact .inr ⟨after,origin _ (List.mem_of_getElem? hit)⟩

theorem Writes.retain {i : Nat} (w : Writes src a b) (found : a[i]? = some r) : b[i]? = some r := by
  obtain ⟨xs,eq,_⟩ := w
  have hit : a.toList[i]? = some r := by simpa using found
  have inside := (List.getElem?_eq_some_iff.mp hit).choose
  have target : b.toList[i]? = some r := by rw [eq,List.getElem?_append_left inside]; exact hit
  simpa using target

structure Emission (src : Line) (p q : Proc) : Prop extends Expansion p q where
  writes : Writes src p.body q.body

theorem Emission.straight (same : Body.header q = Body.header p) (rows : Writes r p.body q.body) (labels : q.labels = p.labels) :
    Emission r p q := ⟨.straight same rows.code labels,rows⟩

theorem Emission.same (p : Proc) : Emission src p p := ⟨.refl p,.nil p.body⟩

theorem Emission.trans (a : Emission src p q) (b : Emission src q u) : Emission src p u :=
  ⟨a.toExpansion.trans b.toExpansion,a.writes.trans b.writes⟩

theorem Emission.push (p : Proc) (h : Stamp r ln) : Emission r p {p with body := p.body.push ln} :=
  ⟨.push p ln,.one h⟩

theorem Emission.source (h : Emission y p q) (src : Stamp x y) : Emission x p q :=
  ⟨h.toExpansion,h.writes.source src⟩

end ViveProofs.CoreSyntax.Body
