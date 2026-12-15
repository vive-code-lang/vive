-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Vacancy.Allocation
import ViveProofs.Libraries.BTree.Traversal.Bank

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Vacancy

open Traversal
namespace Allocation

open Collection
open Range (can next_)
open Resident.Stable.Scratch (fresh permits deny retire grant size_fresh)
open Resident.KeySort.Planning (identity)

private theorem admitted (d : Bundle.Order) : d.admit pol m ↔ can pol m d.size := by
  simp [Bundle.Order.admit,can,permits]
private theorem owned : (Bundle.Order.mk .owner k).pay m true = next_ m k := by
  by_cases h : k=0 <;> simp [Bundle.Order.pay,Bundle.Order.serial,Bundle.Order.attempts,next_,identity,grant,h]
private theorem indexed : (Bundle.Order.mk .sparse k).pay m true = reserved m k := by
  by_cases h : k=0 <;> simp [Bundle.Order.pay,Bundle.Order.serial,Bundle.Order.attempts,reserved,h]
private theorem refused {d : Bundle.Order} (nz : d.size≠0) : d.pay m false=deny m := by
  simp [Bundle.Order.pay,Bundle.Order.attempts,nz,deny]
private theorem returned : (Bundle.Order.mk .owner k).refund out m.owners=retire (fresh m k) out := by
  simp [Bundle.Order.refund,Bundle.Order.ids,retire,fresh,Resident.Stable.Indices.size]

open Collection.Construction

private theorem sameWidth (nz : n ≠ 0) : Tree.arena n = Words.words n := by
  unfold Words.words; rw [if_neg nz]; rfl
private theorem received (pos : n ≠ 0) (fit : Words.fits n) :
    let z := Bundle.issue pol m (Tree.demands n)
    Receipt pol m n z.ok z.mem := by
  have nz : Words.words n≠0 := by have := Words.enough pos; omega
  simp only [Tree.demands,sameWidth pos,Bundle.issue,owned,indexed]
  split <;> rename_i first <;> rw [admitted] at first
  · split <;> rename_i second <;> rw [admitted] at second
    · split <;> rename_i third <;> rw [admitted] at third
      · exact .made ⟨fit,first,second,third⟩
      · simp only [Bundle.Receipt.add,Bundle.Receipt.ok,Option.isNone_some,Bool.false_eq_true,↓reduceIte,returned]
        rw [refused pos]
        exact .noSlots fit first second third
    · simp only [Bundle.Receipt.add,Bundle.Receipt.ok,Option.isNone_some,Bool.false_eq_true,↓reduceIte,returned]
      rw [refused pos]
      exact .noLinks fit first second
  · rw [refused nz]
    exact .noNodes fit first

private theorem vacantImage (nz : n ≠ 0) : Tree.empty m.owners n=image m n := by
  have pos : Words.words n≠0 := by have := Words.enough nz; omega
  simp [Tree.empty,sameWidth nz,image,fields,Vacancy.fields,nodes,links,active,nz,nodeMem,next_,pos,grant,
    Resident.Stable.Scratch.fresh,Construction.fresh,entries,root,top]

private def expectedCall (r : Collection.Input) (n : Nat) (ok : Bool) (after : Memory) : Adapter.Call :=
  ⟨in_ r,r.mem,r.policy,0,ok,#[value r.mem n ok,Library.word (r.scalar "capacity")],after⟩
/-- Relate the constructor plan to the arena and its three allocation receipts. -/
theorem receipt (r : Collection.Input) (nz : n≠0) :
    ∃ ok after, (Tree.planned r false n).spec r=expectedCall r n ok after ∧ Receipt r.policy r.mem n ok after := by
  by_cases h : Tree.fits n
  · let z := Bundle.issue r.policy r.mem (Tree.demands n)
    refine ⟨z.ok,z.mem,?_,received nz (Words.fits_iff.mp h)⟩
    simp only [Tree.planned,Plan.spec,h,↓reduceIte,vacantImage nz]
    change Bundle.result r (in_ r) (out_ r (image r.mem n)) z=_
    unfold Bundle.result expectedCall
    cases z.ok <;> rfl
  · exact ⟨false,r.mem,by simp [Tree.planned,Plan.spec,h]; rfl,.overflow (mt Words.fits_iff.mpr h)⟩

/-- The internal allocator takes the capacity first. The public constructor takes it last. -/
private def reverseFrame (c : Collection.Contract) : Collection.Contract :=
  ⟨c.input.reverse,c.result.bind fun out => .leaf {out with fields:=out.fields.reverse}⟩
private def swapped (x : Adapter.Call) :=
  {x with args:=x.args.toList.reverse.toArray,out:=x.out.toList.reverse.toArray}
private theorem reverse_spec (c : Collection.Contract) (r : Collection.Input) :
    (reverseFrame c).spec r=swapped (c.spec r) := by
  simp [reverseFrame,swapped,Collection.Contract.spec,Collection.Contract.answer,
    Adapter.Diagram.eval_bind,Adapter.Diagram.eval,Collection.interpret,List.map_reverse]

private def build := Collection.Contract.mk Construction.input (Construction.Tree.branch false width)
def request (pol : RunPolicy) (m : Memory) (n : Nat) : Collection.Input :=
  {scalar _ := n.toUInt64,policy:=pol,mem:=m}
private theorem builds (size : n<UInt64.size) :
    let r := request pol m n
    ∃ ok after, build.spec r=expectedCall r n ok after ∧ Receipt pol m n ok after := by
  by_cases h : n=0
  · subst n
    refine ⟨true,identity (identity m),?_,.made ⟨by decide,.inl rfl,.inl rfl,.inl rfl⟩⟩
    rfl
  · let r := request pol m n
    have index : Collection.index r width=n := UInt64.toNat_ofNat_of_lt' size
    obtain ⟨ok,mem,eq,got⟩ := receipt r h
    refine ⟨ok,mem,?_,got⟩
    rw [build,Tree.build r (by rw [index];omega),index,eq]

def plan := reverseFrame build
abbrev Layout (p : Checked) (q : CheckedProc) := Adapter.Implementation plan.spec p q
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := plan.certify? p q

theorem worker (g : Layout p q) (size : n < UInt64.size) :
    ∃ fuel ok mem, Returns p pol fuel (Machine.frame q (args n none)) m ok (args n (value m n ok)) mem ∧
      Receipt pol m n ok mem := by
  obtain ⟨ok,after,eq,h⟩ := builds (pol:=pol) (m:=m) size
  have run := g.executes (request pol m n)
  rw [show plan.spec (request pol m n)=_ from reverse_spec build _,eq] at run
  exact ⟨_,ok,after,run,h⟩

theorem empty (g : Layout p q) :
    ∃ cost, Returns p pol cost (Machine.frame q (args 0 none)) m true (args 0 (some (image m 0))) (identity (identity m)) := by
  obtain ⟨cost,_,_,ran,ok⟩ := worker (pol:=pol) (m:=m) (n:=0) g (by decide)
  obtain ⟨rfl,rfl⟩ := ok.zero
  exact ⟨cost,ran⟩

theorem Receipt.refusal (h : Receipt pol m n false out) : out.held = m.held := by
  cases h <;> simp [retire,deny,links,nodes,nodeMem,linkMem,Range.next_] <;>
    split <;> simp_all [identity,grant] <;> split <;> simp_all [identity,grant]

end Allocation

end Vacancy

end ViveProofs.Libraries.BTree
