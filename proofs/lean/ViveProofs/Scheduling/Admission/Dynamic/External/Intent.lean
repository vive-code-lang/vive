-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Watch
import ViveProofs.Scheduling.Admission.Dynamic.External.Authority
import Vive.Compiler.Correspondence.Lexical.SmallStep.Withheld

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical.SmallStep (permission Current Safe)
open Lexical.SmallStep.Intent (seeks)
open Lexical.SmallStep.Requested (intercept)
open Lexical (HostFrame)
open Lexical.Borrowed (aligned)

private theorem now {x : Store σ} {w : Watch σ} (h : Original key env req args) :
    intercept (some key) (w.given key) req args x ↔ w.intent req args x := by
  cases req
  case launch => simp [intercept,Watch.intent,Watch.own]
  case foreign f => exact w.other (fun eq => h f rfl (NativeLeaf.external.inj eq))
  all_goals rfl

variable {a b : Lexical.SmallStep.Watch ι ω}
private theorem tracked (law : ∀ {env req args s}, permitted env req args → a env req args s → b env req args s)
    (ok : Safe permitted reply_ code state) (h : Current a code state) : Current b code state := by
  induction h with
  | request r => cases ok with
    | request allowed _ => exact .request (law allowed r)
  | enter _ ih => cases ok with
    | seq before _ => exact .enter (ih before)

variable {driver : Provider.Oracle σ} (c : Sequential src p name target nominal true) (ok : c.valid xs)
  (fit : aligned c.proc xs) (h : HostFrame.conforms p driver)
include c ok fit h

theorem intent (w : Watch σ) (x : Store σ) :
    seeks (source src pol driver) w.intent name xs x ↔
      seeks (program src pol (Virtual.symbol p) driver) (intercept (some (Virtual.symbol p)) (w.given (Virtual.symbol p))) name xs x := by
  let b := family c pol
  have agree : Agreement.EqualFrom _ _ _ _ := coupled (pol := pol) (x := x) c ok fit h
  have law {i req args s} (allow : permission b i req args) :
      intercept (some (Virtual.symbol p)) (w.given (Virtual.symbol p)) req args s ↔ w.intent req args s :=
    now (offers c.hidden allow)
  constructor
  · rintro ⟨y,s,steps,request_⟩
    have reached := Agreement.restore agree steps
    exact ⟨y,s,reached,tracked (fun allowed => (law allowed).mpr) (authority c ok fit h reached) request_⟩
  · rintro ⟨y,s,reach,hit⟩
    exact ⟨y,s,Agreement.carry agree reach,tracked (fun allowed => (law allowed).mp) (authority c ok fit h reach) hit⟩

end ViveProofs.Scheduling.Admission.Dynamic.External
