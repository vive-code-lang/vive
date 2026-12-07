-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Header.CounterLoop

/-! For each declaration accepted from the runtime header, both the
    compiler builtin and portable implementation fulfill the same
    width-sensitive contract on every C argument. -/
namespace ViveProofs.Renderer.Header.Counters
open Vive (BitEnd)
open Vive.BitCount (scan leading)
open Vive.C.Scalar Vive.C.Scalar.Header Vive.C.Scalar.Header.Counters
variable {h : Helpers} {fuel n : Nat}

private theorem wide_body (s : BitEnd) (builtin : Bool) (hn : n < 2^64) (enough : 64 ≤ fuel) :
    (wide s builtin).body.eval h [("word",u n)] fuel = some (u (scan s 64 n)) := by
  have val : EvalIn h [("word",u n)] word (u n) := rfl
  unfold wide
  rw [branch (notVal val)]
  by_cases pos : n = 0
  · subst n
    have scanZero : scan s 64 0 = 64 := by cases s <;> simp [scan]
    rw [if_pos (by rfl),scanZero]
    exact done (integer 64 (by decide)) (by decide)
  rw [if_neg (by simpa using pos)]
  have max := CountScan.positive (side := s) pos hn
  cases builtin with
  | true => exact native_ok val pos hn
  | false => exact portable_ok pos hn (by omega)

theorem wide_ok (side : BitEnd) (builtin : Bool) (arg : Number) (enough : 64 ≤ fuel) :
    (wide side builtin).apply h [arg] fuel = some ((Counter.full side).apply arg) := by
  change (wide side builtin).body.eval h [("word",converted .u64 arg.val)] fuel = _
  rw [inWord]
  exact wide_body side builtin (bound arg.val) enough

abbrev Counting (s : BitEnd) (h : Helpers) := ∀ arg, h.count (.full s) arg = some ((Counter.full s).apply arg)

private theorem fallback (calls : Counting s h) (input : EvalIn h env word (num .u32 n)) (hn : n < 2^32) :
    (Body.done (.wordCount (.full s) word)).eval h env k = some (u (scan s 64 n)) := by
  have top : n < 2^64 := by omega
  have size : scan s 64 n ≤ 64 := Vive.BitCount.scan_le s top
  apply done (t := .u64) _ (by omega)
  unfold EvalIn
  rw [Expr.eval,input]
  change h.count _ _ = _
  rw [calls]
  simp [Counter.apply,Counter.parameter,Counter.side,scan,num,pat top]

theorem narrow_ok (s : BitEnd) (builtin : Bool) (arg : Number) (calls : Counting s h) :
    (narrow s builtin).apply h [arg] fuel = some ((Counter.from32 s).apply arg) := by
  change (narrow s builtin).body.eval h [("word",converted .u32 arg.val)] fuel = _
  rw [inShort]
  change _ = some (u (scan s 64 (CType.u32.pattern arg.val)))
  have used := bound32 arg.val
  cases builtin with
  | true =>
    cases s with
    | high => exact short_ok rfl used
    | low => exact low32_ok rfl used
  | false => exact fallback calls rfl used

variable {lib : Vive.C.Scalar.Header.Counters.Library}

private theorem full (ok : Accepted lib) (enough : 64 ≤ fuel) (side : BitEnd) (arg : Number) :
    (lib.full side).apply h [arg] fuel = some ((Counter.full side).apply arg) := by
  have shape : Selection.Either (wide side) (lib.full side) := by
    cases side
    · exact ok.1
    · exact ok.2.1
  rcases shape with eq | eq <;> rw [eq] <;> exact wide_ok side _ arg enough

theorem linked_count (ok : Accepted lib) (base : Helpers) (enough : 64 ≤ fuel) :
    (lib.link base fuel).count = Helpers.specified.count := by
  funext fn arg
  cases fn with
  | full side => exact full ok enough side _
  | from32 side =>
    have calls : Counting side (lib.bindWide base fuel) := full ok enough side
    have shape : Selection.Either (narrow side) (lib.small side) := by
      cases side
      · exact ok.2.2.1
      · exact ok.2.2.2
    change (lib.small side).apply (lib.bindWide base fuel) [arg] fuel = _
    rcases shape with eq | eq <;> rw [eq] <;> exact narrow_ok side _ arg calls

/-- Linking the parsed counter bodies preserves the complete helper
    interface. Sixty-four condition tests suffice for every input. -/
theorem link_eq (ok : Accepted lib) (enough : 64 ≤ fuel) : lib.link Helpers.specified fuel = Helpers.specified := by
  change { Helpers.specified with count := (lib.link Helpers.specified fuel).count } = Helpers.specified
  rw [linked_count ok _ enough]

end ViveProofs.Renderer.Header.Counters
