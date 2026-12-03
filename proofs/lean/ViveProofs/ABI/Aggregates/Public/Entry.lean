-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Aggregates.Public
import ViveProofs.ABI.Aggregates.Providers
import ViveProofs.ABI.Mapped.Words.Ranges
import ViveProofs.ABI.Tuple.Services

/-! Bind the scalar wrapper to the aggregate worker and its exact
    unit. Incoming words satisfy the source frame and supply the
    corresponding cells. Range rejection precedes any host call. -/
namespace ViveProofs.ABI.Aggregates.Public
open Vive.Core Native.MappedC.Bodies Reference
open Vive.C.Mapped
open Vive.C.Scalar (TupleAdapter Destinations Store)
open Vive.C.Scalar.Foreign (Service)
open Vive.Compiler.ValueABI (words entryArgs)
open Vive.Compiler.ValueABI.Rendered (Schema)
open Vive.Compiler.Rendered.Aggregates.Public (Call)
variable {xs : List UInt64} {svc : Service σ} {st : σ} (c : Call src low root n k style action)

abbrev adapter := c.public_.adapter
abbrev space := Vive.C.Mapped.Words.vacant
abbrev args (n k : Nat) (xs : List UInt64) := entryArgs n (n+k) (words xs)
abbrev job (svc : Service σ) (xs : List UInt64) (st : σ) (fuel : Nat) :=
  Body.Providers.invoke c.product.unit space svc (adapter c).target (Vive.C.Mapped.Words.supplied xs) st fuel

abbrev run (svc : Service σ) (xs : List UInt64) (dst : Destinations) (caller : Store) (st : σ) : Tuple.Services.Driver σ :=
  fun n => Body.Providers.public_ c.product svc xs dst caller st n

theorem found : Body.find (Body.parseUnit c.product.unit.definitions (Body.products c.product.unit.declarations))
    (adapter c).target = some c.worker.image.root.worker := (Inventory.contains c.worker.image.selected).2

theorem inputs (xs : List UInt64) : Providers.Inputs c.worker (args n k xs) := Tuple.word_inputs c.original _

theorem initial (len : xs.length = n) : Providers.Initial c.worker.image space m (Vive.C.Mapped.Words.supplied xs) (args n k xs) :=
  ABI.Mapped.Words.frame (s := Schema.framed n k) c.form len

theorem accepted (ok : Tuple.DestinationsOK (adapter c) dst) : run c svc xs dst caller st fuel =
    ((adapter c).finish dst caller (Vive.C.Mapped.Words.status (job c svc xs st fuel).1),(job c svc xs st fuel).2) := by
  have yes := (ABI.Mapped.Words.admission (xs := xs) c.public_.shape).mpr ok
  simp only [run,Body.Providers.public_,Vive.C.Mapped.Words.invoke,c.last,Option.bind_eq_bind,Option.bind,
    c.public_.parsed,found c,guard,if_pos c.form.1,yes]
  rfl

theorem invalid_destination (bad : ¬Tuple.DestinationsOK (adapter c) dst) :
    run c svc xs dst caller st fuel = (Tuple.declined style k caller,st) := by
  have no := mt (Tuple.range_decision _ c.public_.shape.ranges).mp bad
  have stop : Vive.C.Mapped.Words.admit (adapter c) xs dst = some false := by
    rw [ABI.Mapped.Words.admit c.public_.shape,Bool.eq_false_iff.mpr no]
  simp only [run,Body.Providers.public_,Vive.C.Mapped.Words.invoke,c.last,Option.bind_eq_bind,Option.bind,
    c.public_.parsed,found c,guard,if_pos c.form.1,stop,Tuple.Shape.refused c.public_.shape]
  rfl

theorem ranges (link : Vive.C.Views.Helpers.Linked h) :
    Body.Providers.public_ c.product svc xs dst caller st fuel h = run c svc xs dst caller st fuel := by
  have eq := ABI.Mapped.Words.ranges_if (words_ := xs) (dst := dst) link c.public_.shape
  simp only [run,Body.Providers.public_,Vive.C.Mapped.Words.invoke,c.last,Option.bind_eq_bind,Option.bind,c.public_.parsed,eq]

end ViveProofs.ABI.Aggregates.Public
