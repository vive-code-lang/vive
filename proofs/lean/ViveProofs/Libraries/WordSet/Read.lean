-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordSet.Declaration
import Vive.Core.Reference.Library.WordSet.Read.Reader

/-! Observations, ownership release and destructive lookup in
    the word-set facade. The bound is linear in the number of
    physical slots under the high water mark. -/
namespace ViveProofs.Libraries.WordSet
open Vive.Core Reference Library.WordSet
variable {s : Supplied.Snapshot}

def readContract (q : Read.Query) : Contract where
  parameters := [(if q.shared then .view else if q = .release then .take else .edit,collection.resource)] ++
    if q.keyed then [(.value,named "Key")] else []
  result := match q with
    | .release => .result (named "Done") (named "Done")
    | .contains => .result (named "Found") (named "Refused")
    | .take => .result (named "Value") (named "Refused")
    | .remove => .result (named "Empty") (named "Refused")
    | _ => .result (named "Count") (named "Refused")

abbrev ReadCertificate (s : Supplied.Snapshot) (root : String) (q : Read.Query) :=
  Bound s root (readContract q) domains (fun p proc => Read.Certificate p proc q)

def inspectRead (t : Supplied.Translation s root) (q : Read.Query) : Result (ReadCertificate s root q) :=
  bindContract t (collection.qualified q.name) (readContract q) domains (fun p proc => Read.certify? p proc q)

def certifyRead (s : Supplied.Snapshot) (root : String) (q : Read.Query) :
    Result (ReadCertificate s root q) := do inspectRead (← Supplied.certify s root) q

theorem ReadCertificate.result (c : ReadCertificate s root q) (r : Request) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.t.top) (q.args r) r.mem true (q.out r) (q.final r) :=
  c.entry.resultAt (c.worker.worker.executes r)

theorem ReadCertificate.contains (c : ReadCertificate s root .contains) (r : Request) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.t.top) (Read.Query.contains.args r) r.mem true
      #[some r.t.owner,Library.word r.key,Library.word 0,Library.word (if r.key∈r.t.items then 1 else 0)] r.mem := by
  have h := c.result r
  have eq : Read.flag r.has = (if r.key∈r.t.items then 1 else 0) := by
    simp only [Read.flag,Request.has,Table.contains,decide_eq_true_eq]
  simp only [Read.Query.out,Read.Query.result,eq] at h
  exact h

theorem ReadCertificate.removes (c : ReadCertificate s root q) (op : q.erases) (r : Request) :
    let t := q.after r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.t.top) (q.args r) r.mem true (q.out r) r.mem ∧
      t.Valid ∧ t.cap = r.t.cap ∧ (∀ k, k∈t.items ↔ k∈r.t.items ∧ k≠r.key) ∧
      (r.key∉r.t.items → t=r.t) := by
  have ne : q≠.release := fun e => by cases e; contradiction
  have h := c.result r
  rw [Read.Query.final,if_neg ne] at h
  simp only [Read.Query.after,op,↓reduceIte]
  refine ⟨h,erased r.valid _,cap_erase ..,erased_members r.valid _,fun no => ?_⟩
  apply keep
  cases e : place? r.t r.key
  · rfl
  · exact False.elim (no ((resident _).mpr ⟨_,hit r.valid e⟩))

end ViveProofs.Libraries.WordSet
