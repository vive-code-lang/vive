-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Preflight
import ViveProofs.Libraries.Module
import Vive.Core.Reference.Library.Bytes.Fill
import Vive.Core.Reference.Library.Bytes.Reverse
import Vive.Core.Reference.Library.Bytes.Order.Read

/-! S-LIBRARY-042. Public semantics of byte comparisons and edits.
    The caller can inspect the returned length and the entire memory. -/
namespace ViveProofs.Libraries.Bytes
open Vive.Core Reference
open Library.Bytes
open Interleaving (valid)

abbrev FillCertificate (s : Supplied.Snapshot) (root : String) :=
  Scalar s root [.mutbytes,.byte] .word fun _ q => PLift (Fill.Certificate q)

def inspectFill (t : Supplied.Translation s root) : Result (FillCertificate s root) :=
  scalarFrom t _ _ fun _ q => Fill.certify? q

def certifyFill (s : Supplied.Snapshot) (root := "fill") : Result (FillCertificate s root) := do
  inspectFill (← Supplied.certify s root)

/-- Fill the entire view and return its length. The same postcondition
    holds for the expanded source and the selected Reference runner. -/
theorem FillCertificate.fill (c : FillCertificate s root) (backed : valid m v) (ext : v.external)
    (size : sized v) (b : UInt8) :
    ∃ final, Edited v m final (fun _ => b) ∧
      ResultAt c.entry policy (Fill.steps v) (Fill.inputs v b.toUInt64) m true (Fill.outputs v b.toUInt64) final := by
  obtain ⟨final,updated,ran⟩ := Fill.Certificate.fills c.worker.down backed ext size b
  exact ⟨final,updated,c.entry.resultAt ran⟩

theorem FillCertificate.empty (c : FillCertificate s root) (backed : valid m v) (ext : v.external) (zero : v.length = 0) (b : UInt8) :
    ResultAt c.entry policy (Fill.steps v) (Fill.inputs v b.toUInt64) m true (Fill.outputs v b.toUInt64) m := by
  obtain ⟨final,updated,ran⟩ := c.fill backed ext (by unfold sized; rw [zero]; decide) b
  rwa [updated.empty zero] at ran

/-- A malformed input word refuses without reading or editing a byte.
    This covers raw carriers larger than the declared Byte domain. -/
theorem FillCertificate.rejected (c : FillCertificate s root) (v : ByteView) (bad : ¬b ≤ 255) :
    ResultAt c.entry policy 3 (Fill.inputs v b) m false (Fill.inputs v b) m ∧
      ∀ (σ : Type) (oracle : Provider.Oracle σ) (start final : σ) (trace : List (Surface.Event σ)) after,
        Surface.Traces c.entry.meaning root policy oracle (Fill.inputs v b) m start trace after final →
          ∀ ev ∈ trace, checksInput ev.action := by
  obtain ⟨done,safe⟩ := Fill.Certificate.rejects c.worker.down v bad
  exact ⟨c.entry.resultAt done,fun _ _ _ _ _ _ path => c.entry.preflight safe path⟩

abbrev ReverseCertificate (s : Supplied.Snapshot) (root : String) :=
  Scalar s root [.mutbytes] .word fun _ q => PLift (Reverse.Certificate q)

def inspectReverse (t : Supplied.Translation s root) : Result (ReverseCertificate s root) :=
  scalarFrom t _ _ fun _ q => Reverse.certify? q

def certifyReverse (s : Supplied.Snapshot) (root := "reverse") : Result (ReverseCertificate s root) := do
  inspectReverse (← Supplied.certify s root)

/-- Every byte at index i in the resulting view comes from length−1−i.
    Only bytes inside that window can change. -/
theorem ReverseCertificate.reverse (c : ReverseCertificate s root) (backed : valid m v) (ext : v.external) (size : sized v) :
    ∃ final, Edited v m final (Reverse.content v m) ∧
      ResultAt c.entry policy (Reverse.steps v) (Reverse.inputs v) m true (Reverse.outputs v) final := by
  obtain ⟨final,updated,ran⟩ := Reverse.Certificate.reverses c.worker.down backed ext size
  exact ⟨final,updated,c.entry.resultAt ran⟩

theorem ReverseCertificate.short (c : ReverseCertificate s root) (backed : valid m v) (ext : v.external) (length : v.length ≤ 1) :
    ResultAt c.entry policy (Reverse.steps v) (Reverse.inputs v) m true (Reverse.outputs v) m := by
  obtain ⟨final,updated,ran⟩ := c.reverse backed ext (by unfold sized UInt64.size; omega)
  have same : Edited v m final (byte m v) := updated.agrees (fun i h => by
    rw [Reverse.content,show Reverse.mirror v i = i by unfold Reverse.mirror; omega])
  rwa [same.unchanged] at ran

/-- A second invocation restores the original memory, including the
    entire backing of an interior view. -/
theorem ReverseCertificate.twice (c : ReverseCertificate s root) (backed : valid m v) (ext : v.external) (size : sized v) :
    let run := fun m n => ResultAt c.entry policy (Reverse.steps v) (Reverse.inputs v) m true (Reverse.outputs v) n
    ∃ middle, run m middle ∧ run middle m := by
  obtain ⟨middle,updated,first⟩ := c.reverse backed ext size
  obtain ⟨final,changed,last⟩ := c.reverse (updated.confined.valid backed) ext size
  rw [(Reverse.involution updated changed).unchanged] at last
  exact ⟨middle,first,last⟩

private def resultKind : Order.Query → Kind | .equal => .boolean | .compare => .word

abbrev ReadCertificate (s : Supplied.Snapshot) (root : String) (query : Order.Query) :=
  Scalar s root [.bytes,.bytes] (resultKind query) fun p q => Order.Read p q query

def inspectRead (t : Supplied.Translation s root) (query : Order.Query) : Result (ReadCertificate s root query) :=
  scalarFrom t _ _ fun p q => Order.Read.certify? p q query

def certifyRead (s : Supplied.Snapshot) (root : String) (query : Order.Query) :
    Result (ReadCertificate s root query) := do
  inspectRead (← Supplied.certify s root) query

/-- Compare two possibly overlapping views. The first differing unsigned
    byte decides the order, with the shorter view first for equal prefixes.
    Both descriptors and the entire memory survive the call. -/
theorem ReadCertificate.compare (c : ReadCertificate s root .compare) (p : Order.Pair) (fits : p.Sized) :
    ResultAt c.entry policy (c.worker.cost.bound p.common) (Order.PrefixWorker.args p) p.memory true
      (Order.PrefixWorker.outputs p p.order) p.memory :=
  c.entry.resultAt (c.worker.runs p fits policy)

/-- The returned Boolean is true exactly when the views have equal
    lengths and identical bytes throughout that length. -/
theorem ReadCertificate.equal (c : ReadCertificate s root .equal) (p : Order.Pair) (fits : p.Sized) :
    ResultAt c.entry policy (c.worker.cost.bound p.common) (Order.PrefixWorker.args p) p.memory true
      (Order.PrefixWorker.outputs p p.equal) p.memory ∧
      (p.equal = 1 ↔ p.left.length = p.right.length ∧ ∀ i < p.common, p.a i = p.b i) := by
  refine ⟨c.entry.resultAt (c.worker.runs p fits policy),?_⟩
  rw [←p.equal_iff]
  unfold Order.Pair.equal
  split <;> simp_all

inductive Member where
  | fill | reverse | compare | equal
  deriving DecidableEq

def Member.name : Member → String
  | .fill => "fill" | .reverse => "reverse" | .compare => "compare" | .equal => "equal"

def Claim (s : Supplied.Snapshot) : Member → Type
  | .fill => FillCertificate s "fill"
  | .reverse => ReverseCertificate s "reverse"
  | .compare => ReadCertificate s "compare" .compare
  | .equal => ReadCertificate s "equal" .equal

def spec : Interface Member where
  name := "std.bytes"
  forwarding := false
  operations := [.fill,.reverse,.compare,.equal]
  covers := by intro q; cases q <;> decide
  root := Member.name
  Claim := Claim
  select
    | .fill,t => inspectFill t
    | .reverse,t => inspectReverse t
    | .compare,t => inspectRead t .compare
    | .equal,t => inspectRead t .equal

def certifyModule (s : Supplied.Snapshot) := spec.certify s

end ViveProofs.Libraries.Bytes
