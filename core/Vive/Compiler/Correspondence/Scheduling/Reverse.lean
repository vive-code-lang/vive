-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.State

/-! One worklist scan suffices for both directions. Reverse the
    relation on locations, keeping the same set of named workers. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core

private theorem Header.reverse (h : Header a b) : Header b a := by
  obtain ⟨⟨args,slots,read,grants,constants⟩,name,leaf,rows⟩ := h
  exact ⟨⟨args.symm,slots.symm,read.symm,grants.symm,constants.symm⟩,name.symm,leaf.symm,rows.symm⟩

section
variable {p q : Checked} {root : String} {pace : Pace} (cert : Certificate p q root pace)

private theorem worker_eq (inside : name ∈ cert.names) :
    localWorker p name = localWorker q name := by
  obtain ⟨_,_,left,right,h⟩ := cert.lookup name inside
  simp only [localWorker,left,right,Option.any_some,h.header.2.2.1]

private theorem Call.reverse (h : Call ns a b i j op) : Call ns b a j i op := by
  unfold Call at h ⊢
  split <;> simp_all

private theorem Fork.reverse (h : Fork p cert.names a b i j s t) :
    Fork q cert.names b a j i t s := by
  obtain ⟨l,r,insideL,insideR,localL,localR,total,grant⟩ := h
  refine ⟨l.symm,r.symm,l ▸ insideL,r ▸ insideR,?_,?_,total.symm,grant.symm⟩
  · rwa [←l,←worker_eq cert insideL]
  · rwa [←r,←worker_eq cert insideR]

private theorem Rule.reverse (h : Rule p cert.scope a b i j R) :
    Rule q cert.scope b a j i (fun x y => R y x) := by
  cases h with
  | jump l r next => exact .jump r l next
  | ret l r => exact .ret r l
  | fault l r priority => exact .fault r l priority.symm
  | work l r op call yes no => exact .work r l op call.reverse yes no
  | fork l r one two workers no joins =>
    exact .fork r l two one (workers.reverse cert) (fun h => no (workers.2.2.2.2.2.2.1.trans h)) joins

private theorem Motion.reverse (h : Motion p cert.scope a b i j R) :
    Motion q cert.scope b a j i (fun x y => R y x) := by
  cases h with
  | same rule => exact .same (rule.reverse cert)
  | left ok jump finite active next => exact .right ok jump finite active next
  | right ok jump finite active next => exact .left ok jump finite active next

private theorem Simulation.reverse (h : Simulation p cert.scope a b i j) :
    Simulation q cert.scope b a j i := by
  obtain ⟨R,here,closed⟩ := h
  exact ⟨fun x y => R y x,here,fun x y in_ => (closed y x in_).reverse cert⟩

def Certificate.reverse : Certificate q p root pace where
  names := cert.names
  mayRefuse := cert.mayRefuse
  refusals := cert.refusals.trans fallible_symm
  entry := cert.entry
  local_ := (worker_eq cert cert.entry) ▸ cert.local_
  lookup n inside := by
    obtain ⟨a,b,l,r,body⟩ := cert.lookup n inside
    exact ⟨b,a,r,l,body.header.reverse,
      fun local_ => (body.entered (body.header.2.2.1.trans local_)).reverse cert⟩

end
end Vive.Compiler.Correspondence.Scheduling
