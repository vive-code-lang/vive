-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Bodies

namespace Vive.Core.Reference.ByteOrigin
open OctetLifetime (Counts stock locals)
open OctetLifetime.Counts (add)
variable {p : Checked} {i : Nat} {args s : Slots} {v w : ByteView} {pool spare : Counts}

def Supports (pool : Counts) (v : ByteView) := match v.region with
  | .stored id => ∃ width, 0 < pool id width ∧ v.start+v.length ≤ width
  | .immutable data => v.start + v.length ≤ data.size

theorem Held.supports (h : Held v) : Supports pool v := by
  obtain ⟨_,eq,fit⟩ := h.backing
  simpa only [Supports,eq] using fit

theorem bound : Supports (stock m) v ↔ Interleaving.valid m v := by
  cases eq : v.region
  case immutable data => simp [Supports,eq,OctetLifetime.valid_immutable eq]
  simp only [OctetLifetime.valid_extent eq,Supports,eq,stock]
  constructor
  · rintro ⟨width,positive,within⟩
    split at positive <;> first | exact ⟨width,by assumption,within⟩ | contradiction
  · rintro ⟨width,present,within⟩
    exact ⟨width,by simp [present],within⟩

theorem Supports.more (h : Supports pool v) (grow : ∀ i k, pool i k ≤ spare i k) : Supports spare v := by
  unfold Supports at h ⊢
  cases eq : v.region <;> rw [eq] at h
  · obtain ⟨n,held,size⟩ := h
    exact ⟨n,Nat.lt_of_lt_of_le held (grow _ _),size⟩
  · exact h

theorem Supports.plus (h : Supports pool v) : Supports (add spare pool) v := h.more (by intro _ _; unfold add; omega)

theorem Supports.then (h : Supports pool v) (sub : Within v w) : Supports pool w := by
  unfold Supports at h ⊢
  rw [sub.region]
  cases eq : v.region <;> rw [eq] at h
  · obtain ⟨n,held,size⟩ := h
    exact ⟨n,held,Nat.le_trans sub.upper size⟩
  · exact Nat.le_trans sub.upper h

/-- Nested arguments draw backing from the caller's original
    regions and outstanding leases. Allocations made by a sibling
    after the fork do not form part of this grant. -/
structure Input (p : Checked) (args : Slots) (pool : Counts) (sizes : Nat → Nat := fun _ => 1) : Prop where
  arg : ∀ (i : Nat) v, Present args[i]! v → Supports pool (v.extent (sizes i))
  lit : ∀ v, Literal p v → Supports pool v

structure Backing (p : Checked) (args : Slots) (m : Memory) (sizes : Nat → Nat := fun _ => 1) : Prop where
  args : ∀ (i : Nat) v, Present args[i]! v → Interleaving.valid m (v.extent (sizes i))
  literals : ∀ (i : Nat) data, p.byteData[i]? = some data → Interleaving.valid m ⟨i,0,data.size⟩

theorem Backing.input (initial : Backing p args m sizes) : Input p args (stock m) sizes := by
  refine ⟨fun i v h => bound.mpr (initial.args i v h),?_⟩
  rintro v ⟨idx,data,id,found,size⟩
  have whole := bound.mpr (initial.literals _ _ found)
  exact whole.then ⟨id,Nat.zero_le _,by simpa using size⟩

theorem Input.supports (input : Input p args pool sizes) (derived : Derived args[i]! v (sizes i)) : Supports pool v := by
  obtain ⟨w,root,inside⟩ := derived
  exact (input.arg i w root).then inside

theorem Returned.covered [Measure] (initial : Backing p args m (stride p q)) (h : Returned p q args out)
    (restored : OctetLifetime.Restored m n) (formal : i < q.decl.args.length) (has : Present out[i]! v) :
    Interleaving.valid n (span p q i v) := by
  apply restored.valid.mpr
  apply bound.mp
  rcases h.source formal has with (lit | ⟨_,arg⟩) | held
  · exact initial.input.lit _ lit
  · exact initial.input.supports arg
  · exact held.2.supports

theorem Returned.backed [Measure] (initial : Backing p args m (stride p q)) (h : Returned p q args out)
    (restored : OctetLifetime.Restored m n) (formal : i < q.decl.args.length) (has : Present out[i]! v) :
    Interleaving.valid n v :=
  (Within.unscaled v p q i).backed (h.covered initial restored formal has)

private theorem loan (loans : OctetLifetime.Holds q s live) (unique : live.Nodup) (taken : i ∈ live)
    (seen : s[i]! = some (.byteView v)) : Supports (locals q s live) (OctetLifetime.physical q i v) := by
  obtain ⟨view,_,_,current⟩ := loans i taken
  cases Option.some.inj (current.descriptor.symm.trans seen)
  obtain ⟨r,stored⟩ := current.stored
  unfold Supports
  rw [show (OctetLifetime.physical q i v).region = .stored r from stored]
  have start : (OctetLifetime.physical q i v).start = 0 := current.start
  refine ⟨(OctetLifetime.physical q i v).length,?_,by simp [start]⟩
  rw [OctetLifetime.apart unique taken,seen]
  simp [OctetLifetime.claim,stored,ByteRegion.stored?,OctetLifetime.Counts.ticket,add]; omega

theorem Permitted.supports [Measure] (roots : Permitted (scope p q args live s) names v) (safe : Label.unresolved ∉ names)
    (initial : Input p args pool (stride p q)) (leases : OctetLifetime.Holds q s live) (unique : live.Nodup) :
    Supports (add (locals q s live) pool) v := by
  obtain ⟨src,mem,origin⟩ := roots
  cases src with
  | unresolved => exact (safe mem).elim
  | arg j => exact (initial.supports origin).plus
  | literal => exact (initial.lit _ origin).plus
  | held => exact Held.supports origin
  | loan j =>
    obtain ⟨active,_,at_,subset⟩ := origin
    rw [OctetLifetime.Counts.swap]
    exact ((loan leases unique active at_).then subset).plus

end Vive.Core.Reference.ByteOrigin
