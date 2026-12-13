-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Call
import Vive.Core.Native.MappedC.Public
import ViveProofs.ABI.Tuple.Call

/-!
# Admission and publication for the parsed mapped wrapper

Root validity precedes every immediate count read. Every multiplication
used to obtain a byte extent follows the corresponding capacity check.
The caller supplies initialized record fields at valid root addresses.
A worker reply describes its own effects before public result stores.
-/
namespace ViveProofs.ABI.Mapped
open Vive.C.Mapped
open Vive.C.Views (Helpers Region)
open Vive.C.Scalar (TupleResult Store)
open Vive.Core.Native.MappedC (Image)
variable (c : Image rs b q symbol style text)

theorem argument_count (h : Heap) : (c.wrapper.arguments h).length = c.args.length := by
  have n := congrArg List.length c.param
  simp [Wrapper.arguments,c.actuals] at *
  omega

theorem owns (arg : Input) (member : arg ∈ c.wrapper.head.inputs) (r : arg.kind = .record profile) :
    profile.covered := by
  have key := c.owners arg.kind (c.param ▸ List.mem_map_of_mem member)
  rw [r] at key
  exact key

private theorem refuse (caller : Store) : c.wrapper.refusal caller = Tuple.declined style c.count caller := by
  simp only [Wrapper.refusal,Tuple.declined,c.style,c.output]

private theorem result_mem (ptr : ¬style) (inside : i < c.count) :
    Region.result i ∈ c.wrapper.footprints.regions := by
  have no : c.wrapper.head.result.isSome = false := by
    have eq := c.style
    change _ = style at eq
    simpa [Wrapper.byValue,ptr] using eq
  have n : c.wrapper.footprints.results.length = c.count := by
    simp [Wrapper.footprints,Parser.Signature.footprints,footprints,no,c.output]
  apply List.mem_append_right
  exact List.mem_map_of_mem (List.mem_range.mpr (by rw [n]; exact inside))

theorem separate (ptr : ¬style) (ok : c.wrapper.footprints.Admitted h) :
    Tuple.Distinct (c.wrapper.destinations h) c.count := by
  intro i j hi hj same
  by_cases ne : i = j
  · exact ne
  have apart := ok.2.address_ne (result_mem c ptr hi) (result_mem c ptr hj) (by simpa using ne)
    rfl 0 0 (by change 0 < 8; decide) (by change 0 < 8; decide)
  exact (apart same).elim

private theorem length {f : α → Option β} {xs : List α} {ys : List β} (ok : xs.mapM f = some ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some.mp ok
    obtain ⟨_,more,last⟩ := Option.bind_eq_some.mp tail
    cases last
    simp [ih more]

variable {rt : Helpers} {h : Heap} (runtime : rt.Linked) (typed : c.wrapper.footprints.Sized h)
include runtime typed

theorem permits : evaluate c.wrapper.footprints rt h c.wrapper.checks.sequence = some true ↔
    c.wrapper.footprints.Admitted h := by
  rw [Guards.defined c.ordered,Option.some.injEq,Guards.exact c.checks runtime typed]

theorem rejected (bad : ¬c.wrapper.footprints.Admitted h) (worker : Worker) (caller : Store) :
    c.wrapper.run rt h worker caller = Tuple.declined style c.count caller := by
  have no := mt (Guards.exact c.checks runtime typed).mp bad
  simp only [Wrapper.run,Guards.defined c.ordered,Bool.eq_false_iff.mpr no]
  exact refuse c caller

theorem admitted (ok : c.wrapper.footprints.Admitted h) (worker : Worker) (caller : Store) :
    c.wrapper.run rt h worker caller = c.wrapper.finish h (c.wrapper.invoke h worker caller) := by
  simp [Wrapper.run,(permits c runtime typed).mpr ok]

theorem declined (ok : c.wrapper.footprints.Admitted h)
    (reply : c.wrapper.invoke h worker caller = returned)
    (no : ¬c.wrapper.call.status.accepts returned.status)
    (plain : c.wrapper.errors = none) :
    c.wrapper.run rt h worker caller = Tuple.declined style c.count returned.after_ := by
  rw [admitted c runtime typed ok,reply,Wrapper.finish,if_neg no]
  simpa [Wrapper.failure,plain] using refuse c returned.after_

/-- A marked refusal publishes its initialized words and zeroes omitted members. -/
theorem published_refusal (ok : c.wrapper.footprints.Admitted h)
    (reply : c.wrapper.invoke h worker caller = returned)
    (no : ¬c.wrapper.call.status.accepts returned.status)
    (fields : Vive.Core.Native.MappedC.errorSlots q.decl style = some indices)
    (ready : indices.mapM (fun i => i.elim (some 0) (c.wrapper.stagedWord returned)) = some values) :
    c.wrapper.run rt h worker caller = .refused values returned.after_ := by
  simp only [admitted c runtime typed ok,reply,Wrapper.finish,if_neg no,Wrapper.failure,c.errors,fields,ready]

/-- Every initialized output appears once in the struct or its designated
caller object. Other caller cells retain the state left by the worker. -/
theorem published (ok : c.wrapper.footprints.Admitted h)
    (reply : c.wrapper.invoke h worker caller = returned)
    (yes : c.wrapper.call.status.accepts returned.status)
    (ready : c.wrapper.staged.mapM returned.locals = some values)
    (live : ¬style → Tuple.Writable (c.wrapper.destinations h) returned.after_ c.count) :
    Tuple.Delivered style (c.wrapper.destinations h) (values.map fun v => (v.toNat : Int)) returned.after_
      (c.wrapper.run rt h worker caller) := by
  have size : values.length = c.count := by simpa [Wrapper.staged,c.staged] using length ready
  simp only [admitted c runtime typed ok,reply,Wrapper.finish,if_pos yes,ready,c.style]
  exact Tuple.publish _ (by simp [size]) live (fun ptr => separate c ptr ok)

end ViveProofs.ABI.Mapped
