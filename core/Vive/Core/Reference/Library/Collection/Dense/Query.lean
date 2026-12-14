-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Specialize
import Vive.Core.Reference.Library.Collection.Reader
import Vive.Core.Reference.Library.Collection.Laws.Handle
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply

/-! The same handle determines the live count, capacity, empty
    test and empty release. Guards on the live length agree with
    the release branch for every representable length. -/
namespace Vive.Core.Reference.Library.Collection.Dense

inductive Query
  | len | capacity | isEmpty

namespace Query
private abbrev src := Handle.dense.source
abbrev Receiver := {r : Input // Laws.bounded src r}

def answer (r : Input) : Query → UInt64
  | .len => (src.len r).toUInt64
  | .capacity => (src.cap r).toUInt64
  | .isEmpty => if src.len r = 0 then 1 else 0

def contract : Query → Contract
  | .len => Handle.dense.count
  | .capacity => Handle.dense.reserved
  | .isEmpty => Handle.dense.empty

def observed (q : Query) (x : Receiver) :=
  Laws.observed x.val [Handle.dense.owner.ref] 1 (some [.word (q.answer x.val)])

theorem agrees (q : Query) (x : Receiver) : q.contract.spec x.val = q.observed x := by
  cases q
  · exact Handle.dense.count_exact _ true
  · rfl
  · exact Handle.dense.empty_exact _ x.property

def certify? (q : Query) (f : Edit.Format) (p : Checked) (proc : CheckedProc) :
    Option (Adapter.Implementation (f.returned ∘ q.observed) p proc) := do
  let d ← f.read? (q.contract.paths p) (fun _ _ => ⟨_,rfl⟩) proc
  return ⟨d.cost,fun x => by
    have run := d.executes x.val
    simpa only [Function.comp_apply,q.agrees x] using run⟩

end Query

private abbrev receiver := Handle.dense
private abbrev release := receiver.releaseEmpty
private def widen (b : Branch release)
    (x : Adapter.Sample (fun r : Query.Receiver => classify release r.val) b) : Given b :=
  ⟨x.val.val,x.property⟩

private theorem vacant (r : Query.Receiver) :
    (evaluate r.val receiver.len == 0) = (release.spec r.val).ok := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,←UInt64.toNat_inj]
  change index r.val receiver.len = 0 ↔ _
  rw [Handle.len,Laws.atLength _ _ r.property]
  by_cases z : receiver.source.len r.val = 0
  · simp [z,receiver.dispose r.val z]
  · simp [z,receiver.retain r.val z]

/-- The live length fits in a word, so a zero test selects the same
    release outcome as the worker on the original backing. -/
def releasing (p : Checked) :
    Adapter.Cases (fun r : Query.Receiver => release.spec r.val)
      (Branch release) Scalar Term p := { release.paths p with
  classify r := classify release r.val
  world b := world b ∘ widen b
  meaning b x := meaning (widen b x)
  reader b :=
    let generic := (reader p b).specialize (widen b)
    {generic with
     compare op a z :=
      if e : op = .eq ∧ a = .ref receiver.len ∧ z = .lit 0 then
        some ⟨b.out.ok,fun x => by
          rw [e.1,e.2.1,e.2.2]
          exact (vacant x.val).trans (congrArg Adapter.Call.ok (meaning (widen b x)).symm)⟩
      else generic.compare op a z}}

end Vive.Core.Reference.Library.Collection.Dense
