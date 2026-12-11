-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Creation

/-!
# Schedule guarantees of a closed C service

All cases provide the stock comparison. A solo proof transports the
whole prefix to every selector. For an actual joining computation
the finite schedule certificate gives all completed responses and
eventual completion or quiescence under recurrent selection.
-/
namespace Vive.Compiler.Service.Worker

open C.Service (Report Response)
open C.Service.Body.Scheduling (Recurrent)
open Core
variable {c : Product p trusted opts} {model : Backend} {schedule : C.Service.Body.Scheduling.Profile}

inductive Orders (c : Product p trusted opts) (model : Backend := backend c.unit) (schedule : C.Service.Body.Scheduling.Profile := {}) where
  | solo (checked : Certificate c (C.Service.Body.Scheduling.soloAt schedule.granularity) model)
  | joined (fixed : Certificate c (orderAt schedule.granularity id) model) (all : Schedules.Certificate c model schedule)
  | fixed (checked : Certificate c (orderAt schedule.granularity id) model)

def withCreation (c : Product p trusted opts) (model : Backend) (schedule : C.Service.Body.Scheduling.Profile)
    (checkStarts := true) : Result (Orders c model schedule × Creation c model schedule) := do
  if let .ok solo := read c (C.Service.Body.Scheduling.soloAt schedule.granularity) model soloStationary then
    return (.solo solo,⟨.solo,solo⟩)
  let checked ← read c (orderAt schedule.granularity id) model sessionStationary
  if checkStarts then
    if let .ok all := Schedules.certify c model schedule .either then
      return (.joined checked (Schedules.Independent.fixed all),⟨.independent,all⟩)
  let order := match Schedules.certify c model schedule with
    | .ok all => Orders.joined checked all
    | .error _ => Orders.fixed checked
  if checkStarts then
    if let .ok variants := Outcomes.byAdmission c model schedule then
      return (order,⟨.admission,variants⟩)
  return (order,⟨.assumed,()⟩)

def certify (c : Product p trusted opts) (model : Backend := backend c.unit) (schedule : C.Service.Body.Scheduling.Profile := {}) : Result (Orders c model schedule) :=
  (withCreation c model schedule false).map Prod.fst

namespace Orders

def stock : Orders c model schedule → Certificate c (orderAt schedule.granularity id) model
  | .solo v => v.solo_order id
  | .joined v _ | .fixed v => v

def image : Orders c model schedule → Wrapper.Image c.unit c.workers model.observe
  | .solo v => v.toImage
  | .joined _ v => v.toImage
  | .fixed v => v.toImage

def Offered (ticks : Nat → Nat) : Orders c model schedule → Prop
  | .solo _ => True
  | .joined .. => Recurrent ticks
  | .fixed _ => ticks = id

def execute (v : Orders c model schedule) (ticks : Nat → Nat) (env : Bool) (cfg : Runtime.Service.RunOptions) (n : Nat) :=
  v.image.body.execute true env (implementation (orderAt schedule.granularity ticks model.defs) cfg n)

theorem reported (v : Orders c model schedule) (chosen : Offered ticks v) (src : run c.graph cfg = .ok text)
    (ok : v.image.body.environment = false ∨ env = true) :
    ∃ report k, Report.decode text = .ok report ∧ ∀ n ≥ k, v.execute ticks env cfg n = .ok (Response.ordinary model.observe report) := by
  cases v with
  | solo cert =>
    obtain ⟨r,dec,works⟩ := (cert.solo_order ticks).reported src ok
    exact ⟨r,fuel,dec,works⟩
  | joined _ cert =>
    obtain ⟨r,k,dec,_,works⟩ := cert.reported chosen src ok
    exact ⟨r,k,dec,works⟩
  | fixed cert =>
    cases chosen
    obtain ⟨r,dec,works⟩ := cert.reported src ok
    exact ⟨r,fuel,dec,works⟩

theorem fault (v : Orders c model schedule) (chosen : Offered ticks v) (src : Wrapper.completed c.graph cfg = some info)
    (bad : info.text = .error why) (ok : v.image.body.environment = false ∨ env = true) :
    ∃ k, ∀ n ≥ k, v.execute ticks env cfg n = .ok .failure := by
  cases v with
  | solo cert => exact ⟨fuel,fun _ more => (cert.solo_order ticks).fault src bad ok more⟩
  | joined _ cert =>
    obtain ⟨d,_,h⟩ := cert.fault chosen src bad ok
    exact ⟨d,h⟩
  | fixed cert => cases chosen; exact ⟨fuel,fun _ more => cert.fault src bad ok more⟩

theorem invocation (v : Orders c model schedule) (chosen : Offered ticks v) (route : flags? p args = some flags)
    (parsed : Runtime.Service.RunOptions.parse {} flags = .ok cfg) (use_ : observe || Vive.Compiler.Service.selected p)
    (ok : v.image.body.environment = false ∨ env = true) (text_ : Vive.Compiler.reference p args = .ok text) :
    Vive.Compiler.executable p observe policy trusted opts = .ok c.unit ∧ v.image.text ∈ c.unit.definitions ∧
      ∃ report k, Report.decode text = .ok report ∧ ∀ n ≥ k, v.execute ticks env cfg n = .ok (Response.ordinary model.observe report) := by
  rw [c.reference route,parsed] at text_
  exact ⟨c.executable use_,v.image.definition,v.reported chosen ((c.reports cfg).trans text_) ok⟩

end Orders
end Vive.Compiler.Service.Worker
