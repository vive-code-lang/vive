-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Runtime.Ranges
import ViveProofs.Renderer.Views.Runtime.Overlap
import Vive.Core.Native.ViewC.Public
import Vive.Core.ByteRanges.Guards

/-! Link the public wrapper's guards to the active runtime header.
    The reader checks the descriptor layouts, the cached range and the
    complete helper definitions. The proof uses unsigned 64-bit uintptr_t
    and size_t with a flat address space and null at zero. It quantifies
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

theorem admits {value : Bool} (e : Vive.Core.Native.ViewC.Public q symbol value unit)
    (runtime : Checked clang header) (h : Vive.C.Scalar.Helpers) (a : Addresses) :
    preflight unit clang header h a = some true ↔
      ∃ rs, Vive.Core.Native.ViewC.footprints q value = some rs ∧ Admitted a rs := by
  simp [preflight,runtime.parsed,Vive.Core.Native.ViewC.preflight,e.last,e.parsed,e.regions,
    e.checks.linked (linked runtime h)]

open Vive.Core.ByteRanges

private theorem readers_iff (link : Helpers.Linked h) (readers writers : List View)
    (read : ∀ r ∈ readers, r.mode = .read) (write : ∀ w ∈ writers, w.mode = .write) :
    admit (readers ++ writers) ↔
      (∀ row ∈ guardRows (fun _ => true) writers,
        h.valid row.1 ∧ ∀ w ∈ row.2, h.overlap row.1 w = false) ∧
      ∀ r ∈ readers, h.valid r ∧ ∀ w ∈ writers, h.overlap r w = false := by
  have cross (r w : View) (hw : w ∈ writers) (vr : r.fits) (vw : w.fits) :
      h.overlap r w = false ↔ r.loan.compatible w.loan := by
    have a := (valid_iff _).mpr vr
    have b := (valid_iff _).mpr vw
    rw [link.overlap r w a b, overlapOffset_eq a b, no_overlap_iff]
    simp [Vive.Memory.Loan.compatible, View.loan, write w hw]
  rw [guardRows_iff (fun _ => true) (fun w => h.valid w) (fun a b => h.overlap a b = false)]
  simp only [Bool.true_or, true_implies, admit_iff, List.pairwise_append,
    List.forall_mem_append, link.valid, valid_iff]
  constructor
  · rintro ⟨⟨vr, vw⟩, _, ww, rw⟩
    exact ⟨⟨vw, ww.imp_of_mem fun ha hb => (cross _ _ hb (vw _ ha) (vw _ hb)).mpr⟩,
      fun r hr => ⟨vr r hr, fun w hw => (cross _ _ hw (vr r hr) (vw w hw)).mpr (rw r hr w hw)⟩⟩
  · rintro ⟨⟨vw, ww⟩, checked⟩
    have vr := fun r hr => (checked r hr).1
    refine ⟨⟨vr, vw⟩, ?_, ww.imp_of_mem fun ha hb => (cross _ _ hb (vw _ ha) (vw _ hb)).mp,
      fun r hr w hw => (cross _ _ hw (vr r hr) (vw w hw)).mp ((checked r hr).2 w hw)⟩
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj _
    exact .inr ⟨read _ (List.getElem_mem hi), read _ (List.getElem_mem hj)⟩

/-- The flat range tests in `HostABI.bindRanges` decide admission. Reuse
    requires the same writers, including the frame and results. Each skipped
    range must occur among the previously admitted readers. Several ranges
    may share one argument's `same` test. Shape and storage lifetime are
    separate obligations. -/
theorem rebind_iff (link : Helpers.Linked h) (args : List α) (view : α → View)
    (writers old : List View) (reuse : Bool) (same : α → Bool)
    (read : ∀ a ∈ args, (view a).mode = .read) (write : ∀ w ∈ writers, w.mode = .write)
    (bound : reuse → (∀ r ∈ old, r.mode = .read) ∧ admit (old ++ writers))
    (hit : ∀ a ∈ args, reuse → same a → view a ∈ old) :
    ((¬reuse → ∀ row ∈ guardRows (fun _ => true) writers,
        h.valid row.1 ∧ ∀ w ∈ row.2, h.overlap row.1 w = false) ∧
      ∀ a ∈ args, (!reuse || !same a) →
        h.valid (view a) ∧ ∀ w ∈ writers, h.overlap (view a) w = false) ↔
      admit (args.map view ++ writers) := by
  rw [readers_iff link _ writers (by simpa using read) write]
  simp only [List.forall_mem_map]
  cases reuse
  · simp
  · obtain ⟨ro, ok⟩ := bound rfl
    obtain ⟨apart, checked⟩ := (readers_iff link old writers ro write).mp ok
    constructor
    · rintro ⟨_, fresh⟩
      refine ⟨apart, fun a ha => ?_⟩
      cases eq : same a
      · exact fresh a ha (by simp [eq])
      · exact checked _ (hit a ha rfl eq)
    · exact fun both => ⟨fun _ => apart, fun a ha _ => both.2 a ha⟩

end ViveProofs.Renderer.Views.Runtime
