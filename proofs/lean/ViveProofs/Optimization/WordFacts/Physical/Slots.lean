-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Table
import Vive.Core.ReferenceFacts

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference
def Has (s : Slots) (i : Nat) (x : UInt64) := readArg s (.reg i) = .ok x
def ReadsAt (site : Site) (s : Slots) (w : Word) (x : UInt64) := readArg s (site.lowerWord w) = .ok x

theorem has_iff {s : Slots} : Has s i x ↔ s[i]? = some (some (.word x)) := by
  unfold Has readArg liveAt
  cases hit : s[i]? with
  | none => simp [hit,bind,Except.bind,throw]
  | some v =>
    cases v with
    | none => simp [hit,bind,Except.bind,throw]
    | some v => cases v <;> simp [hit,bind,Except.bind,throw,pure,Except.pure]

theorem written {s : Slots} (h : Has (s.set! i (some (.word x))) i y) : y = x := by
  rw [has_iff] at h
  have bound : i < s.size := by simpa using (Array.getElem?_eq_some_iff.mp h).1
  simpa [bound] using h.symm

theorem kept {s t : Slots} (same : t[i]? = s[i]?) (h : Has t i x) : Has s i x :=
  has_iff.mpr (same.symm.trans (has_iff.mp h))

def lowers (site : Site) (op : WordOp) := op.mapOperands site.lowerBinding site.lowerWord
@[simp] theorem write_home (site : Site) (d : Binding) : site.lowerBinding .write d = d.home := by
  cases d <;> rfl

end ViveProofs.Optimization.WordFacts.Physical
