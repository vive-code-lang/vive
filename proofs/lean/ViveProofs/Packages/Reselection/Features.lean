-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Reselection.Paths

/-! Native feature bits and host grants for a reused source worker are
    determined by the closure of that individual source anchor. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core Vive.Compiler.Package
open Instances (concrete Needed)
open NativeWorkers (Basis)
open Dependencies (Inherits)

private theorem find (m : q ∈ (xs : List α)) (yes : pred q = true)
    (unique : ∀ r ∈ xs, pred r = true → r = q) : xs.reverse.find? pred = some q := by
  cases value : xs.reverse.find? pred with
  | none =>
    have no := List.find?_eq_none.mp value _ (List.mem_reverse.mpr m)
    contradiction
  | some r =>
    rw [unique _ (List.mem_reverse.mp (List.mem_of_find?_eq_some value)) (List.find?_some value)]

private theorem flag_iff (only : Exclusive g f) :
    Rebase.Flag f g n bit ↔ Propagates g f (Environment.Direct · bit) n := by
  apply Inherits.congr (fun _ _ => Iff.rfl)
  intro key
  constructor
  · rintro ⟨q,pick,need⟩
    have equal := List.find?_some pick
    exact ⟨q,List.mem_reverse.mp (List.mem_of_find?_eq_some pick),eq_of_beq equal,need⟩
  · rintro ⟨q,m,eq,need⟩
    refine ⟨q,find m (by simp [eq]) ?_,need⟩
    exact fun _ h r => only _ h _ m ((eq_of_beq r).trans eq.symm)

/-- Authored record hooks and installed body symbols occupy separate namespaces.
    Cleanup entries are planned as additional roots. -/
def SeparateCleanup (p : Checked) :=
  ∀ r ∈ p.records, ∀ a ∈ StorageProvider.ofRecord r, ∀ n q,
    p.procedure n = .ok q → a.callee? ≠ some (workerSymbol p.records q (concrete n))

theorem separateCleanup (h : ∀ r ∈ p.records, r.disposer.bind StorageProvider.worker? = none) :
    SeparateCleanup p := by
  intro r m a picked n q _
  have hook := h r m
  cases pool : r.allocator <;> cases drop : r.disposer <;>
    simp [StorageProvider.ofRecord,pool,drop] at picked hook
  all_goals simp_all [StorageProvider.callee?]
  rcases picked with rfl | rfl <;> simp [hook]

private theorem grant_iff (only : Exclusive g f)
    (separate : ∀ q ∈ g.procs, ∀ v ∈ g.procs, ¬Grants.Cleanup g q (f v.decl.name)) :
    Rebase.Grant f g n k ↔ Propagates g f (Grants.Direct g · k) n := by
  have seed (key) : (Rebase.origins f g).Offers g.procs k key ↔
      seeds g f (Grants.Direct g · k) key := by
    apply Symbols.offers_iff
    intro x m y t eq h
    cases only _ m _ t eq
    exact h
  constructor
  · intro req
    induction req with
    | own h => exact .own ((seed _).mp h)
    | call edge _ ih =>
      rcases edge with via | ⟨q,m,_,hook⟩
      · exact .call via ih
      · cases ih with
        | own origin =>
          obtain ⟨v,mem,rfl,_⟩ := origin
          exact (separate q m v mem hook).elim
        | call path _ =>
          obtain ⟨_,_,rfl,_,v,mem,rfl,_⟩ := path
          exact (separate q m v mem hook).elim
  · intro req
    induction req with
    | own h => exact .own ((seed _).mpr h)
    | call edge _ ih => exact .call (.inl edge) ih

def Feature (p : Checked) (name : String) (bit : Nat) := SourceRequires p name (Environment.Direct · bit)

variable (b : Basis p roots trust archive w g prov) (plain : w.named = []) (mono : Resolution.Concrete p)

include b plain in
theorem symbol (m : n ∈ w.reads) : ∃ q, p.procedure n = .ok q ∧
    w.root n = workerSymbol p.records q (concrete n) ∧ w.index.change n = w.root n := by
  obtain ⟨_,q,mq,read,key⟩ := known (selected b plain) ((reads_iff b plain).mp m)
  change q.decl.name = n at key
  exact ⟨q,read,key ▸ assignment b plain mq⟩

include b plain mono in
theorem feature (m : n ∈ w.reads) : Environment.Requires w.graph (w.root n) bit ↔ Feature p n bit := by
  obtain ⟨_,_,_,eq⟩ := symbol b plain m
  rw [b.renamed,Rebase.flag_iff,flag_iff (exclusive b plain),←eq]
  exact propagates (selected b plain) mono (exclusive b plain) ((reads_iff b plain).mp m)

include b plain mono in
theorem grant (m : n ∈ w.reads) (separate : SeparateCleanup p) : Grants.Requires w.graph (w.root n) k ↔ Requires p [n] k := by
  obtain ⟨_,_,_,eq⟩ := symbol b plain m
  have keep := selected b plain
  have records := (KeyLower.sourceGraph_workers (search keep)).1
  have disjoint q (_ : q ∈ g.procs) v (mem : v ∈ g.procs) : ¬Grants.Cleanup g q (w.index.change v.decl.name) := by
    rintro ⟨r,a,⟨record,hook,_⟩,target⟩
    rw [records] at record
    rw [(assignment b plain mem).2,(assignment b plain mem).1] at target
    exact separate r record a hook _ _ ((original keep).mp mem).2 target
  rw [b.renamed,Rebase.grant_iff,grant_iff (exclusive b plain) disjoint,←eq,propagates keep mono (exclusive b plain) ((reads_iff b plain).mp m)]
  unfold SourceRequires Requires Grants.Direct
  rw [records]
  rfl

/-- Changing or promoting other roots preserves this worker's installed
    symbol and exact feature mask. With separate cleanup names, the host
    grants on the selected body are also independent of other roots. -/
theorem preserved (left : Workers.prepare p roots trust archive = .ok w) (lp : w.named = [])
    (right : Workers.prepare p other allowed saved = .ok v) (rp : v.named = [])
    (mono : Resolution.Concrete p) (m : n ∈ w.reads) (k : n ∈ v.reads) :
    w.root n = v.root n ∧
      (environment w.graph).getD (w.root n) 0 = (environment v.graph).getD (v.root n) 0 ∧
      (SeparateCleanup p → ∀ g, Grants.Requires w.graph (w.root n) g ↔ Grants.Requires v.graph (v.root n) g) := by
  obtain ⟨_,_,a⟩ := NativeWorkers.basis left
  obtain ⟨_,_,c⟩ := NativeWorkers.basis right
  obtain ⟨q,r,l,_⟩ := symbol a lp m
  obtain ⟨t,s,h,_⟩ := symbol c rp k
  cases Except.ok.inj (r.symm.trans s)
  refine ⟨l.trans h.symm,?_,fun sep _ => (grant a lp mono m sep).trans (grant c rp mono k sep).symm⟩
  apply Nat.eq_of_testBit_eq
  intro bit
  apply Bool.eq_iff_iff.mpr
  rw [Environment.environment_iff,Environment.environment_iff,feature a lp mono m,feature c rp mono k]

end ViveProofs.Packages.Reselection
