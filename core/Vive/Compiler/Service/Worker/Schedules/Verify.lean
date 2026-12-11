-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Service.Worker.Schedules.Options
import Vive.Compiler.Service.Worker.Schedules.Solo

/-!
# All-order checking at the emitted service boundary

For every launch configuration the search covers the selected creation
policy. Ordinary quiescent outcomes must agree with the public source
observation. The maximum of the finite profile budgets suffices for
the stock native selector.
-/
namespace Vive.Compiler.Service.Worker.Schedules

open C.Service.Body.Parser (translation)
open Core Launch
open Runtime.Service (RunOptions)
open C.Service.Body (Definitions)
open C.Service.Body.Scheduling (Profile Starts Resolved cost cost_ok)
variable {c : Product p trusted opts} {model : Backend} {profile : Profile}

abbrev Tested := Answer × Option Nat

def test (g : Checked) (defs : Definitions) (main : C.Service.Wrapper) (mode : Bool) (profile : Profile) (cfg : RunOptions) (how : Starts := true) : Tested :=
  let expected := Worker.source g cfg mode
  (expected,expected.toOption.bind (fun answer => cost defs cfg main answer Worker.fuel profile how))

def samples (g : Checked) (defs : Definitions) (main : C.Service.Wrapper) (mode := true) (profile : Profile := {}) (how : Starts := true) :
    Profiles {} (test g defs main mode profile (how := how)) [] :=
  beforeResponse how defs main Worker.fuel profile {} (fun domain resume =>
    Worker.cases g mode domain (fun scope out refined seen =>
      match out with
      | .error msg => Profiles.single scope (.error msg,none) (fun cfg ok => by
        have ref : Worker.source g cfg mode = _ := seen cfg ok
        rw [test,ref]
        rfl)
      | .ok answer => resume scope refined answer fun part value sub done =>
          Profiles.single part (.ok answer,value) (fun cfg ok => by
            have ref : Worker.source g cfg mode = _ := seen cfg (sub cfg ok)
            rw [test,ref]
            exact congrArg (Except.ok answer, ·) (done cfg ok)))) []

def maximum : List (Sample (α × Option Nat)) → Nat
  | [] => 0
  | (_,_,limit)::rest => max (limit.getD 0) (maximum rest)

theorem room {x : Sample (α × Option Nat)} (mem : x ∈ xs) : x.2.2.getD 0 ≤ maximum xs := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private def Covered (v : Tested) := ∃ r k, v = (.ok r,some k)

private def each (s : Sample Tested) : Result (PLift (Covered s.2)) := do
  let (cfg,ref,ok) := s
  match ref,ok with
  | .error msg,_ => throw msg
  | .ok _,none =>
    let flags := String.intercalate " " ("--observe" :: Launch.arguments cfg)
    throw s!"could not establish all-order resolution at {flags}"
  | .ok r,some k => return ⟨⟨r,k,rfl⟩⟩

structure Certificate (c : Product p trusted opts) (model : Backend := backend c.unit) (profile : Profile := {}) (how : Starts := true)
    extends Wrapper.Image c.unit c.workers model.observe where
  launches : List (Sample Tested)
  works : ∀ cfg, ∃ answer, Worker.source c.graph cfg model.observe = .ok answer ∧
    Resolved model.defs cfg body answer (maximum launches) profile how

def Certificate.budget (a : Certificate c model profile how) := maximum a.launches

def certify (c : Product p trusted opts) (model : Backend := backend c.unit) (profile : Profile := {}) (how : Starts := true) : Result (Certificate c model profile how) := do
  let w ← Wrapper.read c.unit c.workers model.observe
  let profiles := samples c.graph model.defs w.body model.observe profile how
  let ok ← Certification.all (P := fun x => Covered x.2) each profiles.values
  return ⟨w,profiles.values,fun cfg => by
    obtain ⟨x,mem,seen⟩ := profiles.complete cfg
    obtain ⟨answer,k,h⟩ := ok.down x mem
    have holds := seen.trans h
    have val := congrArg Prod.fst holds
    change Worker.source c.graph cfg model.observe = .ok answer at val
    have success : cost model.defs cfg w.body answer Worker.fuel profile how = some k := by
      have value := congrArg Prod.snd holds
      rw [test,val] at value
      exact value
    obtain ⟨s,ran,witness⟩ := cost_ok success
    exact ⟨answer,val,s,ran,witness.mono (by simpa [h] using room mem)⟩⟩

end Vive.Compiler.Service.Worker.Schedules
