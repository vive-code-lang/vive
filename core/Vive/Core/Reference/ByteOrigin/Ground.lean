-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Analysis

namespace Vive.Core.Reference.ByteOrigin
open Interleaving.Hosted (Stored)
variable {p : Checked} {q : CheckedProc} {s params t : Slots} {v w : ByteView} {x : Label} {i : Nat}
variable {live later : List Nat}

def Literal (p : Checked) (v : ByteView) := ∃ data, p.byteData[v.region]? = some data ∧ v.start+v.length ≤ data.size

theorem Literal.then (h : Literal p v) (sub : Within v w) : Literal p w := by
  obtain ⟨_,lit,fit⟩ := h
  exact ⟨_,by rw [sub.region]; exact lit,Nat.le_trans sub.upper fit⟩

abbrev Ground := Label → ByteView → Prop

/-- The interpretation of a source position in its current activation.
    A parameter is interpreted against the actual arguments at entry.
    A lease is interpreted against the lender's active descriptor. -/
def scope (p : Checked) (params : Slots) (live : List Nat) (s : Slots) : Ground
  | .literal,v => Literal p v
  | .arg i,v => Derived params[i]! v
  | .loan i,v => i ∈ live ∧ ∃ parent, s[i]! = some (.byteView parent) ∧ Within parent v
  | .unresolved,_ => True

abbrev supplied (p : Checked) (params : Slots) := scope p params [] #[]

def Permitted (g : Ground) (origins : Roots) (v : ByteView) := ∃ x ∈ origins, g x v
def SlotMap (g : Ground) (roots : Map) (s : Slots) (i : Nat) := ∀ v, Present s[i]! v → Permitted g (roots i) v
def Every (g : Ground) (roots : Map) (s : Slots) := ∀ i, SlotMap g roots s i
def Knows (ids : List Nat) (g : Ground) (roots : Map) (s : Slots) := ∀ i ∈ ids, SlotMap g roots s i

theorem Permitted.move {g : Ground} {ls rs : Roots} (h : Permitted g ls v) (take : ∀ x ∈ ls, x ∈ rs) :
    Permitted g rs v := by
  obtain ⟨x,member,ok⟩ := h
  exact ⟨x,take _ member,ok⟩

theorem Permitted.rebase {g h : Ground} (here : Permitted g ls v) (same : ∀ x, g x v → h x v) : Permitted h ls v := by
  obtain ⟨x,member,ok⟩ := here
  exact ⟨x,member,same x ok⟩

theorem Permitted.then (h : Permitted (scope p params live s) ls v) (sub : Within v w) :
    Permitted (scope p params live s) ls w := by
  obtain ⟨x,member,cert⟩ := h
  refine ⟨x,member,?_⟩
  cases x
  · exact Derived.then cert sub
  · exact Literal.then cert sub
  · obtain ⟨held,parent,source,within⟩ := cert
    exact ⟨held,parent,source,within.then sub⟩
  · trivial

theorem same_scope (sub : ∀ i ∈ live, i ∈ later) (held : ∀ i ∈ live, t[i]! = s[i]!)
    (old : scope p params live s x v) : scope p params later t x v := by
  cases x <;> try exact old
  obtain ⟨current,r,here,inside⟩ := old
  exact ⟨sub _ current,_,(held _ current).trans here,inside⟩

theorem Knows.widen (cert : Knows ids g from_ s) (fits : Allows ids from_ to_) : Knows ids g to_ s :=
  fun i at_ v read => (cert i at_ v read).move (fits _ at_)

theorem recognizes (typed : Stored p q s) (fact : Present s[i]! v) : tracks p q i := by
  obtain ⟨value,at_,seen⟩ := fact
  unfold tracks
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr fun free => excludes (typed i value at_) free seen

theorem Knows.all (state : Knows (selected p q) g ms s) (exact_ : s.size = q.decl.slots.length) (typed : Stored p q s) :
    Every g ms s := by
  intro i v h
  have what := recognizes typed h
  obtain ⟨value,at_,seen⟩ := h
  have inside := Ownership.inFrame at_
  exact state i (by simp [selected,what,←exact_,inside]) v ⟨value,at_,seen⟩

theorem Every.derived (known : Every (scope p params live s) ms s) (span : Derived s[i]! v) :
    Permitted (scope p params live s) (ms i) v := by
  obtain ⟨w,source,within⟩ := span
  exact (known i w source).then within

def StoredAt (p : Checked) (q : CheckedProc) (params : Slots) (pc : Nat) (s : Slots) :=
  Knows (selected p q) (scope p params (OctetLifetime.active q pc) s) (roots (labels p q pc)) s

def Returned (p : Checked) (q : CheckedProc) (params out : Slots) :=
  ∀ i < q.decl.args.length, SlotMap (supplied p params) (gives q) out i

end Vive.Core.Reference.ByteOrigin
