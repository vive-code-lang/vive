-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Index.Probe
import Vive.Core.Reference.Library.BytePool.Index.Digest
import Vive.Core.Reference.Library.WordMap.Candidate
import Vive.Core.Reference.Library.Collection.Delegate

/-! Both reads and insertions run these three selected workers.
    A supplied digest skips the first one only. -/
namespace Vive.Core.Reference.Library.BytePool.Index
open Machine Adapter Collection.Delegate

private def mix (x : Request) : Call :=
  let key := some (Value.reference (.word x.key.raw))
  ⟨#[key,none],x.r.mem,x.r.policy,0,true,#[key,x.probe.hash],x.r.mem⟩

private def mix? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation mix p q) := do
  let c ← body? q WordMap.Candidate.hashCode 1
  return ⟨⟨3,0⟩,fun x => WordMap.Candidate.hashed (k:=x.key.raw) c.down⟩

private def probe? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation spec p q) := do
  let c ← certify? p q
  return ⟨c.cost,runs c⟩

structure Lookup (W V : Type) where
  cells : V
  policy : Payload W V
  query : V
  mask : W
  raw : W
  hash : W
  cursor : W
  ordinal : W

namespace Lookup
variable (l : Lookup W V)
private def policySlot : Symbol W (Payload W V) := Symbol.object (Payload.ref l.policy)
private def bytes : Symbol W (Payload W V) := .object (.atom l.query)
def digest : Pattern W (Payload W V) :=
  ⟨#[l.policySlot,l.bytes,.vacant],true,#[l.policySlot,l.bytes,.word (.ref l.raw)],0⟩
def placement : Pattern W (Payload W V) :=
  let raw := Symbol.object (Payload.ref (.word (.ref l.raw)))
  ⟨#[raw,.vacant],true,#[raw,.word (.ref l.hash)],0⟩
def probe (hit : Bool) : Pattern W (Payload W V) :=
  let base := #[.object (.ref (.atom l.cells)),.word (.ref l.mask),.word (.ref l.hash),l.policySlot,l.bytes]
  let row := Payload.tuple [.word (.ref l.hash),.word (.ref l.ordinal)]
  ⟨base++#[.vacant,.vacant,.vacant],hit,
    base++#[.word (.ref l.cursor),.word (.lit (if hit then 0 else 1)),if hit then .object (.ref row) else .vacant],0⟩

structure Describes (cached hit : Bool) (e : Env W (Payload W V)) (x : Request) : Prop where
  groups : cached=false → Digest.count x.r ≤ e.units
  depth : x.probe.search.depth ≤ e.units
  digest : Index.hash x=packet e 0 l.digest (Digest.count x.r)
  placement : mix x=packet e 0 l.placement 0
  resident : spec x=packet e 0 (l.probe hit) x.probe.search.depth

def worker? [DecidableEq W] [DecidableEq V] [DecidableEq Instr] {e : World I W (Payload W V)} (p : Checked)
    (src : I → Request) (h : ∀ x,l.Describes cached hit (e x) (src x)) : Summarize e p := fun q f m =>
  (if no : cached=false then
    service 0 l.digest src (fun x=>(h x).groups no) (fun x=>(h x).digest) (hash? p) q f m else none) <|>
  service 0 l.placement src (fun _=>Nat.zero_le _) (fun x=>(h x).placement) (mix? p) q f m <|>
  service 0 (l.probe hit) src (fun x=>(h x).depth) (fun x=>(h x).resident) (probe? p) q f m

end Lookup
end Vive.Core.Reference.Library.BytePool.Index
