-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Ordinal.Region
import ViveProofs.Text.Prefix
import ViveProofs.Wire.Decimal
import ViveProofs.Renderer.Views.Ordinal.Access
import ViveProofs.Renderer.Views.Iteration.Words
import ViveProofs.Renderer.Views.Iteration.Slots

/-! Identify whether the incoming physical edge enters through
    the guard or advances a live path within this region. -/
namespace ViveProofs.Renderer.Views.Ordinal
open Vive.Core Reference Native.ViewC.Ordinal

open Vive.C.Views (Worker Block)
open Vive.C.Views.Control (Attached name)
open Vive.Core.Native.ViewC.Ordinal
variable {q : CheckedProc} {w : Worker} {b : Block}

/-- The label of an attached instruction decodes to its source PC. -/
theorem header_read (marked : name entry = Vive.C.label pc) : headerPC? entry = some pc := by
  have strip : (Vive.C.label pc).drop 1 = toString pc := by
    apply String.ext
    rw [ViveProofs.Text.drop_eq]
    rfl
  rw [headerPC?,marked,strip,(ViveProofs.Wire.Numeral.rendered pc).parse]

theorem header_site (read : headerPC? entry = some head) (marked : name entry = Vive.C.label pc) :
    pc = head :=
  Option.some.inj ((header_read marked).symm.trans read)

theorem index (mark : name label = Vive.C.label pc) (mem : label ∈ labels) (valid : pc < q.code.size) :
    pc ∈ indices q labels := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr valid,List.contains_iff_mem.mpr (List.mem_map.mpr ⟨label,mem,mark⟩)⟩

theorem edgeFence_incoming (closed : edgeFence w labels entry pass stay) (atGate : w.fetch entry = some gate)
    (fetch : w.fetch src = some b) (edge : dst ∈ b.targets) (mem : dst ∈ labels) :
    (src = entry ∧ b = gate ∧ pass dst) ∨ (src ∈ labels ∧ stay dst b) := by
  obtain ⟨_,_,rows,_⟩ := List.lookup_eq_some_iff.mp fetch
  have out := List.all_eq_true.mp closed (src,b) (by rw [rows]; simp)
  have ok := List.all_eq_true.mp out dst edge
  simp only [List.contains_iff_mem.mpr mem,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with ⟨rfl,e⟩ | ⟨here,one⟩
  · exact .inl ⟨rfl,Option.some.inj (fetch.symm.trans atGate),e⟩
  · exact .inr ⟨List.contains_iff_mem.mp here,one⟩

theorem fence_ (r : Region q w) (fetch : w.fetch src = some b) (edge : dst ∈ b.targets) (mem : dst ∈ r.labels) :
    (src = r.entry ∧ b = carrier r.gate r.cells ∧ dst = r.gate.yes) ∨ (src ∈ r.labels ∧ inside r.head dst b r.cells) := by
  simpa using edgeFence_incoming r.closed r.fetch fetch edge mem

def regular (b : Block) := !(b matches .mark _ | .preheader _ | .opening _ | .increment _)

theorem primitive (ok : b.eval vars slots heap = some (.running out)) : regular b := by
  cases b <;> first | rfl | cases ok


def isolated (b : Block) := regular b && !primary b

theorem origin (h : regular b) (eq : b = carrier d cells) : False := by
  subst b
  cases cells <;> contradiction

theorem carries (h : regular b) (on : inside head dst b (some ms)) :
    primary b ∧ name dst ≠ Vive.C.label head := by
  cases b <;> first | contradiction | simpa only [inside,Bool.and_eq_true,bne_iff_ne] using on

theorem incoming (step : RawStep q policy pc s dst t) : pc < q.code.size := by
  cases step <;> exact (Array.getElem?_eq_some_iff.mp (by assumption)).1

def Cells (r : Region q w) (entry : Slots) (lap : Nat) (count : UInt64) (cs : Vive.C.Views.Slots) :=
  r.cells.isSome → Iteration.Installed cs w.vars.length (Iteration.frame r.lanes entry lap count)

structure Trace (r : Region q w) (policy : RunPolicy) (pc : Nat) (s : Slots) (cs : Vive.C.Views.Slots)
    (entry : Slots) (lap : Nat) (x y k : UInt64) : Prop where
  size : q.decl.slots.length ≤ entry.size
  opened : Opened r.spec entry x y k
  path : Path q r.head (indices q r.labels) policy entry lap pc s
  cells : Cells r entry lap k cs

def Running (q : CheckedProc) (w : Worker) (policy : RunPolicy) (label : String) (pc : Nat) (s : Slots) (cs : Vive.C.Views.Slots) :=
  ∀ r : Region q w, label ∈ r.labels → Attached w label pc → pc < q.code.size → ∃ entry lap x y k,
    Trace r policy pc s cs entry lap x y k

end ViveProofs.Renderer.Views.Ordinal
