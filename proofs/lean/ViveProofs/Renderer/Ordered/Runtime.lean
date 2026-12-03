-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Runtime.Finish

/-! The checked runtime header gives the exact admission and write of
the forward count call. Expansion of the call in the ordered C region
preserves its control flow and the contents of the lap-count pointer. -/
namespace ViveProofs.Renderer.Ordered.Runtime
open Vive.C.Scalar Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Runtime
open Vive.C.Views.Runtime (Body Bindings lookup number)
open Renderer.Views.Runtime (TestAt)
variable {ctx : Bindings} {lo hi stride value : UInt64} {inclusive : Bool}

private theorem checked_inc (f : Frame ctx lo hi stride value) (nz : stride ≠ 0) :
    Body.result "count" ctx (.branch Expected.full Expected.failed
      (Expected.set (.binary .add Expected.k Expected.one) Expected.finish)) =
      some (.fromCount (if value < Forward.capacity lo stride then some (value+1) else none)) := by
  have add : Workers.WordVal (lookup ctx) (.binary .add Expected.k Expected.one) (value+1) :=
    (read f.k).inc.2
  rw [branch f.maximum,failed,f.fresh,Expected.set,bind add,finish (f.set _) nz,←ready_inc]
  simp only [beq_iff_eq]
  split <;> rfl

theorem arm (f : Frame ctx lo hi stride 0) (nz : stride ≠ 0) :
    Body.result "count" ctx (Expected.arm inclusive) =
      some (.fromCount (Forward.count? inclusive lo hi stride)) := by
  have x : WordInput (lookup ctx) Expected.first lo := read f.first
  have y : WordInput (lookup ctx) Expected.limit hi := read f.limit
  have step : WordInput (lookup ctx) Expected.step stride := read f.step
  have active := TestAt.flag (Forward.active_eval (inclusive := inclusive) x y)
  have down : TestAt .specified ctx Expected.down false := TestAt.flag (flag f.down)
  have q := Forward.quotient_eval (inclusive := inclusive) x y step nz
  rw [Expected.arm,branch active,branch down,if_neg Bool.false_ne_true]
  unfold Forward.count?
  by_cases enter : (Forward.cmp inclusive).eval lo hi = true
  · rw [if_pos enter,if_pos enter]
    cases inclusive with
    | false =>
      rw [if_neg Bool.false_ne_true,Expected.set,bind (inc_left q),finish (f.set _) nz]
      have eq := ready_inc (Forward.capacity lo stride) (Forward.index false lo hi stride)
      rw [if_neg (index_lt_max enter)] at eq
      rw [eq]
    | true =>
      rw [if_pos rfl,Expected.set,bind q.2,checked_inc (f.set _) nz]
  · rw [if_neg enter,if_neg enter,finish f nz]
    simp [ready,UInt64.le_iff_toNat_le]

private theorem selected (ok : Corresponds lib) (inclusive : Bool) (step : UInt64) :
    lib.arms.lookup (CountParams.forward inclusive step).relation = some (Expected.arm inclusive) := by
  cases inclusive
  · exact ok.2.1
  · exact ok.2.2

theorem computed (ok : Corresponds lib) (nz : stride ≠ 0) :
    lib.call lo hi (.forward inclusive stride) =
      some (.fromCount (Forward.count? inclusive lo hi stride)) := by
  rw [Library.call,ok.1,offset,selected ok]
  exact arm (frame _ _ _ _) nz

/-- A conforming external helper implements the word count and writes
only on admission for the forward, zero-phase pretest. -/
def Conforms (lib : Library) :=
  ∀ lo hi p i, p.forward? = some i →
    lib.call lo hi p = some (.fromCount (Forward.count? i lo hi p.step))

theorem linked (checked : Checked header) : Conforms checked.library := by
  intro lo hi p i mode
  obtain ⟨eq,nz⟩ := forward_params mode
  exact (congrArg (checked.library.call lo hi) eq).trans (computed checked.accepted nz)

theorem mathematical (ok : Conforms lib) (mode : p.forward? = some inclusive) :
    ∃ result, lib.call lo hi p = some result ∧
      result.value.map UInt64.toNat = (ascent (Forward.cmp inclusive) p.step).count? lo.toNat hi.toNat ∧
      result.admitted = result.value.isSome := by
  exact ⟨_,ok lo hi p inclusive mode,(Forward.count_exact inclusive (forward_params mode).2).symm,rfl⟩

theorem expansion {s : State} (ok : Conforms lib)
    (body : (Count.runtime x y p).actions? dst fallback = some as)
    (hx : WordInput (s.lookup addr) x lo) (hy : WordInput (s.lookup addr) y hi) :
    execute addr as k s = (lib.call lo hi p).bind (Outcome.resume addr dst fallback k s) := by
  obtain ⟨i,mode,actions⟩ := Option.bind_eq_some.mp body
  cases Option.some.inj actions
  rw [ok lo hi p i mode,Forward.execute_actions hx hy (forward_params mode).2]
  cases Forward.count? i lo hi p.step <;> rfl

end ViveProofs.Renderer.Ordered.Runtime
