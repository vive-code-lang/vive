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

private theorem grant_iff (only : Exclusive g f) :
    Rebase.Grant f g n k ↔ Propagates g f (Grants.Direct g · k) n := by
  apply Inherits.congr (fun _ _ => Iff.rfl)
  intro key
  constructor
  · rintro ⟨q,pick,need⟩
    obtain ⟨m,same⟩ := Symbols.pick_origin pick
    exact ⟨q,m,same,need⟩
  · rintro ⟨q,m,same,need⟩
    classical
    have has : ∃ k, Grants.Direct g q k := ⟨k,need⟩
    refine ⟨q,?_,need⟩
    unfold Symbols.pick
    apply find m (by simp [Rebase.origins,same,has])
    intro d hit ok
    exact only _ hit _ m ((of_decide_eq_true ok).1.trans same.symm)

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
theorem grant (m : n ∈ w.reads) : Grants.Requires w.graph (w.root n) k ↔ Requires p [n] k := by
  obtain ⟨_,_,_,eq⟩ := symbol b plain m
  have keep := selected b plain
  have records := (KeyLower.sourceGraph_workers (search keep)).1
  rw [b.renamed,Rebase.grant_iff,grant_iff (exclusive b plain),←eq,propagates keep mono (exclusive b plain) ((reads_iff b plain).mp m)]
  unfold SourceRequires Requires Grants.Direct
  rw [records]
  rfl

/-- Changing or promoting other roots preserves this worker's installed
    symbol, exact feature mask and set of required host grants. -/
theorem preserved (left : Workers.prepare p roots trust archive = .ok w) (lp : w.named = [])
    (right : Workers.prepare p other allowed saved = .ok v) (rp : v.named = [])
    (mono : Resolution.Concrete p) (m : n ∈ w.reads) (k : n ∈ v.reads) :
    w.root n = v.root n ∧
      (environment w.graph).getD (w.root n) 0 = (environment v.graph).getD (v.root n) 0 ∧
      (∀ g, Grants.Requires w.graph (w.root n) g ↔ Grants.Requires v.graph (v.root n) g) := by
  obtain ⟨_,_,a⟩ := NativeWorkers.basis left
  obtain ⟨_,_,c⟩ := NativeWorkers.basis right
  obtain ⟨q,r,l,_⟩ := symbol a lp m
  obtain ⟨t,s,h,_⟩ := symbol c rp k
  cases Except.ok.inj (r.symm.trans s)
  refine ⟨l.trans h.symm,?_,fun _ => (grant a lp mono m).trans (grant c rp mono k).symm⟩
  apply Nat.eq_of_testBit_eq
  intro bit
  apply Bool.eq_iff_iff.mpr
  rw [Environment.environment_iff,Environment.environment_iff,feature a lp mono m,feature c rp mono k]

end ViveProofs.Packages.Reselection
