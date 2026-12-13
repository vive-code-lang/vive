-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.VectorSearch.Model

namespace ViveProofs.Libraries.Authored.VectorSearch
open Vive.Core Reference Library IndexedSort
open StructuralKeys (bit)

def code (op : Operation) (region search : String) : List Instr :=
  let slots := match op with | .bound _ => [5,3,4] | .binary => [6,3,4,5]
  [.step (.call region [] [0,1,2,op.slot] []) 1 6,
   .step (.call search [] slots []) 2 5,
   .step (.bin .add 4 (.reg 4) (.reg 1)) 3 3,
   .step (.drop op.slot) 4 4,.ret true,
   .step (.drop op.slot) 6 6,.ret false]

structure Search (op : Operation) (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  key : StructuralKeys.Plan
  declared : StructuralKeys.Declared rs .ordering ty key
  run : ∀ (r : Query key) (h : r.valid), ∃ fuel i b,
    Returns p r.policy fuel (Machine.frame q (op.inner (r.window h) r.needle none none)) r.mem true
      (op.inner (r.window h) r.needle (reg i) (word (bit b))) r.mem ∧ op.answer r h i b

private def inner? (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) :
    (op : Operation) → Option (Search op rs p q ty)
  | .bound side => do
    let g ← Slices.Bounds.named? side rs p q ty
    return ⟨g.worker.key,g.worker.witness.declared,fun r h => by
      obtain ⟨n,i,ran,answer⟩ := g.run (pol:=r.policy) (m:=r.mem) (r.live h) r.ready
      exact ⟨n,i,false,ran,answer⟩⟩
  | .binary => do
    let g ← Slices.Binary.inspect rs p q ty
    return ⟨g.key,g.bound.worker.witness.declared,fun r h => Slices.Binary.run g (r.live h) r.ready⟩

structure Worker (op : Operation) (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  region : Target p
  search : Target p
  body : Body q (code op region.name search.name) 1
  open_ : Body region.proc Slices.Region.code 1
  slice : Search op rs p search.proc ty

def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) (op : Operation) :
    Option (Worker op rs p q ty) := do
  let region ← target p q 0
  let search ← target p q 1
  let body ← body? q (code op region.name search.name) 1
  let open_ ← body? region.proc Slices.Region.code 1
  return ⟨region,search,body.down,open_.down,←inner? rs p search.proc ty op⟩

private def output (op : Operation) (i : Nat) (b : Bool) (s : Bank) :=
  match op with | .bound _ => s.set 4 (reg i) | .binary => (s.set 4 (reg i)).put 5 (bit b)

private theorem releaseView (v : Slices.View) (held : liveAt (packed n s) i = .ok v.value) :
    runOp pol (packed n s) m (.drop i) = .ok ⟨true,packed n (s.set i none),m⟩ := by
  simp [runOp,held,release,Slices.View.value,Slices.View.range,bind,pure,Except.bind,Except.pure,
    packed_set,-Array.set!_eq_setIfInBounds]

theorem run (g : Worker op rs p q ty) (r : Query g.slice.key) :
    Produces p r.policy (Machine.frame q (op.args r none none)) r.mem (op.post r) := by
  let b := g.body
  let s := (((Bank.empty.set 0 (some r.source)).set 1 (reg r.lo)).set 2 (reg r.hi)).set 3 (ref r.needle)
  refine Produces.start b (s:=s) (n:=op.slot+1) ?_ (by cases op <;> rfl)
  obtain ⟨_,opened⟩ := r.opened g.open_ (p:=p)
  refine At.call g.region (b.site 0) (·.set op.slot r.loan) opened (by cases op <;> rfl)
    (restore_set (by cases op <;> rfl)) ?_
  by_cases h : r.valid
  · rw [show r.loan = (r.window h).slot from dif_pos h]
    obtain ⟨_,i,hit,ran,answer⟩ := g.slice.run r h
    refine At.call g.search (b.site 1) (output op i hit) ran (by cases op <;> rfl) ?_ ?_
    · cases op with
      | bound _ => exact restore_set rfl
      | binary => exact restore_pair rfl
    have sum : i.toUInt64+r.lo.toUInt64 = (r.lo+i).toUInt64 := by rw [add,Nat.add_comm]
    refine At.bin (b.site 2) sum (by cases op <;> rfl) ?_
    refine At.clear (b.site 3) op.slot (releaseView (r.window h) (by cases op <;> rfl)) ?_
    refine At.finish (b.site 4) (op.args r (reg (r.lo+i)) (word (bit hit))) (by cases op <;> rfl) ?_
    rw [Operation.post,dif_pos h]
    exact ⟨rfl,i,hit,rfl,rfl,answer⟩
  · rw [show r.loan = none from dif_neg h]
    refine At.finish (b.site 6) (op.args r none none) (by cases op <;> rfl) ?_
    simp [Operation.post,h]

end ViveProofs.Libraries.Authored.VectorSearch
