-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetProbe.Reader
import Vive.Core.Reference.Library.WordSet.Lookup

/-! The resolved key locates the same predecessor and slot as
    a comparison of the actual query with each loaned resident. -/
namespace Vive.Core.Reference.Library.WordSet.Find
open Adapter

def keys (K : Type) [Key K] [QueryKey K] : SetProbe.Keys K :=
  ⟨WordDeque.Resident.value,QueryKey.same,Key.digest,Key.work⟩

private def same (x : SetProbe.Pair UInt64) := x.item == x.key
private def env (b : Bool) (x : Sample same b) : Env Bool Unit where
  scalar key := if key then x.val.key else x.val.item
  object _ := .word 0
  memory _ := x.val.mem
  policy := x.val.policy
private def pair (vote : UInt64) : Structured Bool Unit :=
  #[.object (.ref (.word (.ref false))),.object (.ref (.word (.ref true))),.word (.lit vote)]
private def pat (b : Bool) : Pattern Bool (Payload Bool Unit) :=
  ⟨pair 1,true,pair (if b then 1 else 0),0⟩
private theorem means (b : Bool) (x : Sample same b) :
    (pat b).eval (World.structured (env b) x)=SetProbe.comparison (keys UInt64) x.val := by
  unfold SetProbe.comparison
  rw [show (keys UInt64).same x.val.item x.val.key=b from x.property];rfl
private def tests (p : Checked) : Cases (SetProbe.comparison (keys UInt64)) Bool Bool (Payload Bool Unit) p :=
  ⟨[false,true],by decide,same,fun b => World.structured (env b),pat,means,fun vote =>
    {primitive:=structured? (env vote),compare:=fun op a b => match op,a,b with
      | .eq,.ref false,.ref true => some ⟨vote,fun x => x.property⟩
      | _,_,_ => none}⟩

variable {K : Type} [Key K] [QueryKey K]
class Compare (K : Type) [Key K] [QueryKey K] where
  read? : ∀ p, SetProbe.Compare (keys K) p

instance : Compare UInt64 where read? p := (tests p).certify?

def probe (r : Request K) : SetProbe.Query (keys K) where
  dir := r.t.dir
  fits := r.valid.fits
  count := r.t.len
  cells := r.t.row.cells
  key := r.query
  get := r.t.get
  nodes := r.t.chain r.query
  walk := r.valid.paths.walk _
  slot := by
    intro i h
    have lt := Nat.lt_of_lt_of_le (r.valid.index h) r.valid.extent
    refine ⟨lt,?_⟩
    rw [r.t.row.read i lt,r.valid.cell h];rfl
  mem := r.mem
  policy := r.policy

theorem route (r : Request K) : bucket r.t.cap r.query=bucket r.t.cap r.key := by
  unfold bucket;rw [r.digest]

variable [DecidableEq K]
theorem cut (r : Request K) : (probe r).cut=locate r.t r.key := by
  have equal : (probe r).nodes=r.t.chain r.key := by unfold Table.chain;rw [←route];rfl
  rw [SetProbe.Query.cut,equal]
  apply Cut.agree
  intro i h
  change QueryKey.same (r.t.get i) r.query=(r.t.get i==r.key)
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  exact QueryKey.agrees r.invariant _ _ ((resident _).mpr ⟨i,r.valid.stored h⟩)

def args (r : Request K) := SetProbe.args (probe r)
abbrev argIndex := SetProbe.argIndex
def loan (r : Request K) := SetProbe.loan (probe r)
def spec (r : Request K) : Call :=
  let pos := (r.position.offset r.t.cap).toUInt64
  ⟨args r none none none,r.mem,r.policy,r.work,r.index.isSome,args r (word pos) (argIndex r.index) (loan r r.index),r.mem⟩

theorem resolved (r : Request K) : SetProbe.spec (probe r)=spec r := by
  have e := cut r
  have price : (probe r).work=r.work := by unfold SetProbe.Query.work;rw [e];rfl
  have idx : (SetProbe.begin_ (probe r)).index=r.index := congrArg found e
  have ptr : (SetProbe.begin_ (probe r)).position=(r.position.offset r.t.cap).toUInt64 := by
    change ((pred (home r.t.cap r.query) (probe r).cut.before).offset r.t.cap).toUInt64=_
    rw [e,home,route];rfl
  unfold SetProbe.spec SetProbe.answer
  rw [price,idx,ptr];rfl

abbrev Worker (p : Checked) (q : CheckedProc) (K : Type := UInt64) [Key K] [QueryKey K] [DecidableEq K] :=
  Implementation (spec (K:=K)) p q
def raw? [Compare K] (p : Checked) (q : CheckedProc) : Option (Worker p q K) := do
  let c ← SetProbe.certify? (Compare.read? (K:=K) p) q
  return ⟨c.cost,fun r => by rw [←resolved];exact c.executes (probe r)⟩

end Vive.Core.Reference.Library.WordSet.Find
