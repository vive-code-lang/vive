-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Bytes
import Vive.Core.Reference.Library.Bytes.Edit.Reader

/-! Bind the same byte edits through callers. The resulting memory
    is the unique update of the selected window with its specified
    contents. Rejected fill arguments fail during scalar preflight. -/
namespace ViveProofs.Libraries.Bytes
open Vive.Core Reference Library.Bytes

def parameters : Edit.Query → List Kind | .fill => [.mutbytes,.byte] | .reverse => [.mutbytes]
abbrev EditCertificate (s : Supplied.Snapshot) (root : String) (q : Edit.Query) :=
  Scalar s root (parameters q) .word fun p proc => Edit.Certificate p proc q
def inspectEdit (t : Supplied.Translation s root) (q : Edit.Query) : Result (EditCertificate s root q) :=
  scalarFrom t _ _ fun p proc => Edit.certify? p proc q
def certifyEdit (s : Supplied.Snapshot) (root : String) (q : Edit.Query) := Supplied.certify s root >>= fun t => inspectEdit t q

theorem EditCertificate.edits (c : EditCertificate s root q) (r : Edit.Request) :
    let m := Edit.final q r
    Edited r.v r.m m (Edit.content q r) ∧
      ResultAt c.entry r.policy (c.worker.worker.cost.bound (Edit.units q r.v)) (Edit.args q r) r.m true (Edit.output q r) m :=
  ⟨Edit.edited q r,c.entry.resultAt (c.worker.worker.executes r)⟩

theorem EditCertificate.empty (c : EditCertificate s root q) (r : Edit.Request) (e : r.v.length=0) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (Edit.units q r.v)) (Edit.args q r) r.m true (Edit.output q r) r.m := by
  obtain ⟨edit,run⟩ := c.edits r
  rwa [edit.empty e] at run

theorem EditCertificate.rejected (c : EditCertificate s root .fill) (w : Edit.Wide) :
    let args := Fill.inputs w.v w.b
    ResultAt c.entry w.policy (show Edit.Reject _ _ from c.worker.preflight).cost.fixed args w.m false args w.m ∧
      ∀ (σ : Type) (oracle : Provider.Oracle σ) (start final : σ) (trace : List (Surface.Event σ)) after,
        Surface.Traces c.entry.meaning root w.policy oracle args w.m start trace after final →
          ∀ ev ∈ trace, checksInput ev.action := by
  obtain ⟨done,safe⟩ := Edit.Certificate.rejects c.worker w
  exact ⟨c.entry.resultAt done,fun _ _ _ _ _ _ path => c.entry.preflight safe path⟩

def ClientClaim (s : Supplied.Snapshot) : Member → Type
  | .fill => EditCertificate s "fill" .fill
  | .reverse => EditCertificate s "reverse" .reverse
  | .compare => ReadCertificate s "compare" .compare
  | .equal => ReadCertificate s "equal" .equal

def client : Interface Member where
  name := spec.name
  forwarding := true
  operations := spec.operations
  covers := spec.covers
  root := Member.name
  Claim := ClientClaim
  select
    | .fill,t => inspectEdit t .fill
    | .reverse,t => inspectEdit t .reverse
    | .compare,t => inspectRead t .compare
    | .equal,t => inspectRead t .equal

end ViveProofs.Libraries.Bytes
