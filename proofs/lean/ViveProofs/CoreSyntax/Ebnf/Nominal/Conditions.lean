-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Nominals
import ViveProofs.CoreSyntax.Ebnf.Nominal.Layout

/-! The host name and allocator symbols receive their remaining
    lexical constraints from the Core declaration checker. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal
open Vive.Core (Record StorageAllocator Result)
open Vive.Core.Foreign (isCSymbol)
open Vive.Core.Check (checkRecord checkRecords checkDeclarations records_checked record_checked)
open Vive.Core.Result (bind_ok)

def Allocator (a : Option StorageAllocator) :=
  ∀ x, a = some x → isCSymbol x.allocate ∧ isCSymbol x.release ∧ x.allocate ≠ x.release

structure Approved (r : Record) : Prop where
  concrete : r.isHostView → r.params = []
  symbols : Allocator r.allocator
  dispose : Disposer r.disposer

private theorem reject (q : Bool) {failure : String} {rest : Result Unit}
    (h : (if q then .error failure else rest) = .ok x) : q = false := by
  cases q
  · rfl
  · cases h

theorem hostName (ok : checkRecord p find r = .ok ()) (flag : r.isHostView) : r.params = [] := by
  unfold checkRecord at ok
  split at ok <;> try contradiction
  simp only [pure_bind] at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,attrs,_⟩ := bind_ok ok
  have h := reject (r.isHostView && !r.params.isEmpty) attrs
  simpa [flag] using h

private theorem perm (ok : checkRecords p = .ok rs) : rs.Perm p.records := by
  unfold checkRecords at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,sorted⟩ := bind_ok ok
  exact Vive.Core.Check.orderRecords_perm sorted

private theorem inspect {step : Record → α → Result (ForInStep α)}
    (next : ∀ r s u, step r s = .ok u → (Allocator r.allocator ∧ Disposer r.disposer) ∧ ∃ t, u = .yield t)
    (ok : forIn (rs : List Record) init step = .ok out) : ∀ r ∈ rs, Allocator r.allocator ∧ Disposer r.disposer := by
  induction rs generalizing init with
  | nil => simp
  | cons r rs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨_,first,rest⟩ := bind_ok ok
    obtain ⟨valid,_,rfl⟩ := next _ _ _ first
    exact List.forall_mem_cons.mpr ⟨valid,ih rest⟩

private theorem disposer_ok (ok : Vive.Core.Check.checkDisposer r = .ok ()) : Disposer r.disposer := by
  unfold Vive.Core.Check.checkDisposer at ok
  cases d : r.disposer
  · rfl
  · simp only [d] at ok
    split at ok
    · rename_i valid; simpa only [Disposer, Option.all] using valid
    · cases ok

theorem providers (ok : checkDeclarations p locals mode = .ok rs) (member : r ∈ p.records) :
    Allocator r.allocator ∧ Disposer r.disposer := by
  unfold checkDeclarations at ok
  obtain ⟨sorted,sort,ok⟩ := bind_ok ok
  obtain ⟨_,scan,_⟩ := bind_ok ok
  apply inspect (ok := scan) ?_ r ((perm sort).symm.subset member)
  intro s acc u h
  dsimp only at h
  constructor
  · obtain ⟨_,checkedDrop,rest⟩ := bind_ok h
    obtain ⟨_,_,rest⟩ := bind_ok rest
    constructor
    · intro a e
      simp only [e] at rest
      split at rest <;> try contradiction
      rename_i valid
      simpa [and_assoc] using valid
    · exact disposer_ok checkedDrop
  · repeat' first
      | solve | cases h; exact ⟨_,rfl⟩
      | obtain ⟨_,_,h⟩ := bind_ok h
      | split at h
      | dsimp only at h

theorem approved (ok : checkDeclarations p locals mode = .ok rs) (mem : r ∈ p.records) : Approved r := by
  obtain ⟨_,checked⟩ := records_checked ok
  obtain ⟨pool,drop⟩ := providers ok mem
  exact ⟨hostName (record_checked checked mem),pool,drop⟩

end ViveProofs.CoreSyntax.Ebnf.Nominal
