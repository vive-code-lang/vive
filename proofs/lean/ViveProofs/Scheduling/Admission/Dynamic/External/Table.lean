-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Invocation
import ViveProofs.Scheduling.Admission.Dynamic.External.Behavior

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Dynamic.Enumeration (scan Inventory Covers Stable Rows)
open Dynamic.History (pack packed marker sequence)

private theorem uniform {p : Nat → List Bool → Prop} (h : Covers (fun xs => ∃ n, ∀ k ≥ n, p k xs) ts) :
    ∃ n, ∀ k ≥ n, Covers (p k) ts := by
  induction h with
  | done h => obtain ⟨n,ok⟩ := h; exact ⟨n,fun k big => .done (ok k big)⟩
  | fork _ _ il ir =>
    obtain ⟨n,L⟩ := il
    obtain ⟨m,R⟩ := ir
    exact ⟨max n m,fun k big => .fork (L k (by omega)) (R k (by omega))⟩

namespace Invocation
variable {q : Invocation σ}

theorem unique (h : q.response b r left) (other : q.response b s right) : left = right ∧ r = s := by
  obtain ⟨_,eq,run⟩ := h
  obtain ⟨_,same,go⟩ := other
  cases Except.ok.inj (same.symm.trans eq)
  obtain ⟨val,states⟩ := unique_result run go
  obtain ⟨mem,serve⟩ := Prod.mk.inj states
  obtain ⟨bits,host⟩ := Prod.mk.inj serve
  exact ⟨Prod.ext val (Prod.ext mem host),bits⟩

/-- Enumerate exactly the finite grant lists consumed and
    their final responses. Each budget bounds a source probe. -/
def collect (q : Invocation σ) (tries fuel : Nat) := scan (q.attempt tries fuel) fuel []

def Complete (q : Invocation σ) := ∃ tries fuel rows, q.collect tries fuel = some rows

variable (h : q.collect tries fuel = some rows)
include h

theorem checked : Inventory (q.attempt tries fuel) [] rows := Enumeration.inventory h

theorem listed : (bits,out) ∈ rows ↔ q.grants bits out := by
  have valid := checked h
  constructor
  · intro mem; exact q.offered (valid.hits mem)
  · intro grant_
    obtain ⟨pre,tail,eq,w,mem⟩ := Enumeration.compact.mp valid.cover (pack bits marker)
    have other := q.offered (valid.hits mem)
    obtain ⟨rfl,rfl⟩ := unique (q.response_iff.mpr ⟨bits,rfl,grant_⟩) (q.response_iff.mpr ⟨pre,eq,other⟩)
    rwa [packed eq]

theorem total : q.Total :=
  q.total_cover.mpr ((checked h).cover.mono fun _ ⟨v,mem⟩ => ⟨v,(listed h).mp mem⟩)

theorem outcomes : out ∈ rows.map Prod.snd ↔ ∃ b r, q.response b r out := by
  constructor
  · intro mem
    obtain ⟨⟨xs,y⟩,found,rfl⟩ := List.mem_map.mp mem
    exact ⟨_,marker,q.response_iff.mpr ⟨xs,rfl,(listed h).mp found⟩⟩
  · rintro ⟨_,_,prod⟩
    obtain ⟨choices,_,s⟩ := q.response_iff.mp prod
    exact List.mem_map.mpr ⟨_,(listed h).mpr s,rfl⟩

omit h in
/-- A finite table exists exactly when the invocation returns
    or refuses on every possible grant stream. The number of
    polls per call, calls and grants may all vary by path. -/
theorem complete_iff : q.Complete ↔ q.Total := by
  constructor
  · rintro ⟨_,_,_,run⟩; exact total run
  · intro every
    have tree := (q.total_cover.mp every).mono (fun _ ⟨_,r⟩ => q.enough r)
    obtain ⟨k,ok⟩ := uniform (p := fun k => Stable (q.attempt k)) tree
    obtain ⟨n,go⟩ := Enumeration.ample (ok k (Nat.le_refl _))
    exact ⟨k,n,Option.isSome_iff_exists.mp (go n (Nat.le_refl _) n (Nat.le_refl _))⟩

end Invocation

end ViveProofs.Scheduling.Admission.Dynamic.External
