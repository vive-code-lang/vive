-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Callbacks.Borrowed.Transcript

/-! The public record-pointer wrapper validates its actual typed object’s alignment, range and separation from the result. Clients passing admission expose the host’s final word under an arbitrary finite callback dialogue. Every intervening callback reads the same borrowed field. -/
namespace ViveProofs.Protocols.Callbacks.Borrowed

open Vive Core Core.Reference
open Vive.Core.Reference.Library
open C.Callback.Borrowed (Enough)
open C.Callback.Borrowed.Public (Admits)
open Renderer.Views.ABI (Caller Objects)
open Callbacks.Client (Written)

variable (b : Image .read files req name)
variable {header : String} {m : Memory} {h : Caller} (rt : C.Views.Runtime.Checked clang header) (macros : C.Scalar.Helpers)
include rt

theorem Image.checks (addr : C.Views.Addresses) :
    preflight b.header (library clang header macros) addr = some true ↔ Admits b.header addr := by
  have shape : b.header.record.isNone = false := by rw [b.result.public_.layout]; rfl
  have ok := C.Callback.Borrowed.Public.exact b.result.public_.checks (Renderer.Views.Runtime.linked rt macros) (a := addr)
  simpa [preflight,library,rt.parsed,shape] using ok

theorem Image.rejects (bad : ¬Admits b.header h.addresses) :
    invoke b.unit (library clang header macros) n cb h heap = .returned (.flag false) heap := by
  have shape : b.header.record.isNone = false := by rw [b.result.public_.layout]; rfl
  have denied := mt (C.Callback.Borrowed.Public.exact b.result.public_.checks (Renderer.Views.Runtime.linked rt macros)).mp bad
  simp [invoke,b.result.public_.parsed,preflight,shape,library,rt.parsed,denied,publish]

omit rt in
private theorem valid (bias : UInt64) (s : BorrowedCallback.Script .read) : C.Callback.Borrowed.Scoped bias s := by
  induction s with
  | done r => trivial
  | ask _ old k ih => exact ⟨True.intro,ih _ _⟩

theorem Image.readCell (room : Enough b.unit n) (allow : Admits b.header h.addresses)
    (given : argument true h m.regions = some bias) (dst : Objects h 1 m.regions)
    (s : BorrowedCallback.Script .read) (cb : C.Callback.Host C.Callback.Borrowed.Pointer)
    (linked : cb (BorrowedCallback.symbol .read) [] = some (C.Callback.Borrowed.lower s).encode)
    (policy : RunPolicy) (log : List (BorrowedCallback.Turn .read)) :
    let r := (s.journal bias).result
    Replays b s policy bias m log r ∧ Written h m.regions (invoke b.unit (library clang header macros) n cb h m.regions) r := by
  have shape : b.header.record.isSome = true := by rw [b.result.public_.layout]; rfl
  have caller : Incoming b (library clang header macros) h m bias := ⟨(b.checks rt macros _).mpr allow,by rwa [shape],dst⟩
  obtain ⟨source,native,_⟩ := b.equivalent room caller s (valid bias s) linked policy log
  exact ⟨source,native⟩

end ViveProofs.Protocols.Callbacks.Borrowed
