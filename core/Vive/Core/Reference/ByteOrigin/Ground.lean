-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Analysis
import Vive.Core.Reference.OctetLifetime

namespace Vive.Core.Reference.ByteOrigin
open Interleaving.Hosted (Stored)
variable {p : Checked} {q : CheckedProc} {s params t : Slots} {v w : ByteView} {x : Label} {i : Nat}
variable {live later : List Nat}

def Literal (p : Checked) (v : ByteView) :=
  ∃ (id : Nat) (data : Array UInt8), v.region = .stored id ∧ p.byteData[id]? = some data ∧ v.start+v.length ≤ data.size

theorem Literal.then (h : Literal p v) (sub : Within v w) : Literal p w := by
  obtain ⟨_,_,id,lit,fit⟩ := h
  exact ⟨_,_,sub.region.trans id,lit,Nat.le_trans sub.upper fit⟩

/-- An image issued from an initialized octet source needs no region ticket. -/
def Held (v : ByteView) := ∃ raw image, sharedOctets raw = .ok image ∧ Within image v

theorem Held.then (h : Held v) (sub : Within v w) : Held w := by
  obtain ⟨raw,image,read,range⟩ := h
  exact ⟨raw,image,read,range.then sub⟩

theorem Held.backing (h : Held v) : ∃ data, v.region = .immutable data ∧ v.start + v.length ≤ data.size := by
  obtain ⟨raw,image,read,range⟩ := h
  obtain ⟨data,rfl⟩ := FrameOccupancy.Composition.shared_image read
  exact ⟨data.data,range.region,by simpa using range.upper⟩

abbrev Ground := Label → ByteView → Prop

/-- The interpretation of a source position in its current activation.
    A parameter is interpreted against the actual arguments at entry.
    A lease is interpreted against the lender's active descriptor. -/
def scope [Measure] (p : Checked) (q : CheckedProc) (params : Slots) (live : List Nat) (s : Slots) : Ground
  | .literal,v => Literal p v
  | .arg i,v => Derived params[i]! v (stride p q i)
  | .loan i,v => i ∈ live ∧ ∃ parent, s[i]! = some (.byteView parent) ∧ Within (OctetLifetime.physical q i parent) v
  | .unresolved,_ => True
  | .held,v => Held v

abbrev supplied [Measure] (p : Checked) (q : CheckedProc) (params : Slots) := scope p q params [] #[]

def Permitted (g : Ground) (origins : Roots) (v : ByteView) := ∃ x ∈ origins, g x v
def SlotMap [Measure] (p : Checked) (q : CheckedProc) (g : Ground) (roots : Map) (s : Slots) (i : Nat) := ∀ v, Present s[i]! v → Permitted g (roots i) (span p q i v)
def Every [Measure] (p : Checked) (q : CheckedProc) (g : Ground) (roots : Map) (s : Slots) := ∀ i, SlotMap p q g roots s i
def Knows [Measure] (p : Checked) (q : CheckedProc) (ids : List Nat) (g : Ground) (roots : Map) (s : Slots) := ∀ i ∈ ids, SlotMap p q g roots s i

theorem Permitted.move {g : Ground} {ls rs : Roots} (h : Permitted g ls v) (take : ∀ x ∈ ls, x ∈ rs) :
    Permitted g rs v := by
  obtain ⟨x,member,ok⟩ := h
  exact ⟨x,take _ member,ok⟩

theorem Permitted.rebase {g h : Ground} (here : Permitted g ls v) (same : ∀ x, g x v → h x v) : Permitted h ls v := by
  obtain ⟨x,member,ok⟩ := here
  exact ⟨x,member,same x ok⟩

theorem Permitted.then [Measure] (h : Permitted (scope p q params live s) ls v) (sub : Within v w) :
    Permitted (scope p q params live s) ls w := by
  obtain ⟨x,member,cert⟩ := h
  refine ⟨x,member,?_⟩
  cases x
  · exact Derived.then cert sub
  · exact Literal.then cert sub
  · obtain ⟨held,parent,source,within⟩ := cert
    exact ⟨held,parent,source,within.then sub⟩
  · trivial
  · exact Held.then cert sub

theorem same_scope [Measure] (sub : ∀ i ∈ live, i ∈ later) (held : ∀ i ∈ live, t[i]! = s[i]!)
    (old : scope p q params live s x v) : scope p q params later t x v := by
  cases x <;> try exact old
  obtain ⟨current,r,here,inside⟩ := old
  exact ⟨sub _ current,_,(held _ current).trans here,inside⟩

theorem Knows.widen [Measure] (cert : Knows p q ids g from_ s) (fits : Allows ids from_ to_) : Knows p q ids g to_ s :=
  fun i at_ v read => (cert i at_ v read).move (fits _ at_)

theorem recognizes (typed : Stored p q s) (fact : Present s[i]! v) : tracks p (Check.slotAt q.decl i) := by
  obtain ⟨value,at_,seen⟩ := fact
  unfold tracks
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr fun free => excludes (typed i value at_) free seen

theorem Knows.all [Measure] (state : Knows p q (selected p q) g ms s) (exact_ : s.size = q.decl.slots.length) (typed : Stored p q s) :
    Every p q g ms s := by
  intro i v h
  have what := recognizes typed h
  obtain ⟨value,at_,seen⟩ := h
  have inside : i < q.decl.slots.length := exact_ ▸ Ownership.inFrame at_
  refine state i (Analysis.Indexed.mem_matching.mpr ?_) v ⟨value,at_,seen⟩
  simpa only [Check.slotAt_eq,getElem!_pos q.decl.slots i inside,getElem?_pos q.decl.slots i inside,Option.any_some] using what

theorem Every.derived [Measure] (known : Every p q (scope p q params live s) ms s) (src : Derived s[i]! v (stride p q i)) :
    Permitted (scope p q params live s) (ms i) v := by
  obtain ⟨w,source,within⟩ := src
  exact (known i w source).then within

def StoredAt [Measure] (p : Checked) (q : CheckedProc) (params : Slots) (pc : Nat) (s : Slots) :=
  Knows p q (selected p q) (scope p q params (OctetLifetime.active q pc) s) (roots (labels p q pc)) s

def Returned [Measure] (p : Checked) (q : CheckedProc) (params out : Slots) :=
  ∀ i < q.decl.args.length, SlotMap p q (supplied p q params) (gives q) out i

end Vive.Core.Reference.ByteOrigin
