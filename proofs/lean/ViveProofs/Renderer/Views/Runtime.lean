-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Runtime.Ranges
import ViveProofs.Renderer.Views.Runtime.Overlap
import Vive.Core.Native.ViewC.Public

/-! Link the public wrapper's guards to the active runtime header.
    The reader checks both descriptor layouts, the cached range and
    all four helper definitions. The proof uses flat unsigned 64-bit
    addresses for uintptr_t and extents for size_t, and quantifies
    over arbitrary compiler constant-detection hints. -/
namespace ViveProofs.Renderer.Views.Runtime
open Vive.C.Views Vive.C.Views.Runtime

/-- The unsigned C operations are defined even on the addresses
    rejected by the wrapper. -/
theorem total (ok : Checked clang header) (h : Vive.C.Scalar.Helpers) (a b : Vive.Core.ByteRanges.View) :
    (ok.library.valid.eval h (inputs a)).isSome ∧ (ok.library.opened h a).isSome ∧
      (ok.library.overlap.eval h (pair a b)).isSome ∧ (ok.library.pair h a b).isSome := by
  rw [ok.shape]
  have ov := overlap_total (h := h) clang a b
  have present : ((Expected.overlap clang).eval h (pair a b)).isSome := by
    cases v : (Expected.overlap clang).eval h (pair a b)
    · change Option.map _ _ = some _ at ov
      rw [v] at ov; contradiction
    · rfl
  exact ⟨by simp [Expected.library,validity],by simp [opened],present,by simp [endpoints_test]⟩

/-- The actual helper bodies implement the interval predicates. -/
theorem linked (ok : Checked clang header) (h : Vive.C.Scalar.Helpers) : Helpers.Linked (ok.library.link h) := by
  rw [ok.shape]
  constructor
  · intro a; simp [Library.link,Expected.library,validity]
  · intro a; simp [Library.link,opened]
  · intro a b left right
    have pair := overlap_valid (h := h) clang left right
    change ((Option.map Prod.fst ((Expected.overlap clang).eval h (Vive.C.Views.Runtime.pair a b))).getD false) = _
    exact congrArg (fun x => x.getD false) pair
  · intro a b; simp [Library.link,endpoints_test]

def preflight (unit : Vive.C.Export) (clang : Bool) (header : String) (h : Vive.C.Scalar.Helpers) (a : Addresses) :
    Option Bool := do
  let lib ← Parser.library clang header
  Vive.Core.Native.ViewC.preflight unit a (lib.link h)

theorem admits (e : Vive.Core.Native.ViewC.Public q symbol value unit)
    (runtime : Checked clang header) (h : Vive.C.Scalar.Helpers) (a : Addresses) :
    preflight unit clang header h a = some true ↔
      ∃ rs, Vive.Core.Native.ViewC.footprints q value = some rs ∧ Admitted a rs := by
  simp [preflight,runtime.parsed,Vive.Core.Native.ViewC.preflight,e.last,e.parsed,e.regions,
    e.checks.linked (linked runtime h)]

end ViveProofs.Renderer.Views.Runtime
