-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Service.Worker.Schedules.Inspect
import Vive.Compiler.Service.Worker.Schedules.Solo

/-!
# All-order checking at the emitted service boundary

For every launch configuration the search covers the selected creation
policy. Ordinary quiescent outcomes must agree with the public source
observation. The maximum of the finite profile budgets suffices for
the stock native selector.
-/
namespace Vive.Compiler.Service.Worker.Schedules

open Core Launch
open Runtime.Service (RunOptions)
open C.Service.Body (Definitions)
open C.Service.Body.Scheduling (Monitor Goal Profile Starts Resolved cost cost_ok examine)
variable {c : Product p trusted opts} {model : Backend} {profile : Profile}

abbrev Tested := Answer × Option Nat

def test (g : Checked) (defs : Definitions) (main : C.Service.Wrapper) (mode : Bool) (profile : Profile) (cfg : RunOptions) (how : Starts := true) : Tested :=
  let expected := Worker.source g cfg mode
  (expected,expected.toOption.bind (fun answer => cost defs cfg main answer Worker.fuel profile how))

private def prefixGoal (how : Starts) (defs : Definitions) (profile : Profile) :=
  profile.observing defs (fun _ => false) how

private theorem accepts (profile : Profile) (how : Starts) :
    (profile.goal defs main out how).Relaxes (prefixGoal how defs profile) := by
  constructor
  · cases how <;> exact fun _ h => h
  · intro s done
    cases how
    · contradiction
    · simp [prefixGoal,Profile.observing,Profile.independent,Monitor.goal] at done
      simp [Profile.goal,Profile.observing,Profile.independent,Monitor.goal,done]

/-- Refused mandatory starts need no source response. Defer the
    source option splits until the first ordinary quiescent outcome. -/
private def afterResponse (answers : Responses g) (mode : Bool) {profile : Profile} {probe : Goal}
    (ok : ∀ out, (profile.goal defs main out how).Relaxes probe)
    (resume : Resume how defs main Worker.fuel profile.granularity probe domain goal)
    (smaller : Domain.Refines scope domain)
    (done : Continue scope (test g defs main mode profile (how := how)) goal) : Build scope goal :=
  answers.cases mode scope fun part out sub seen =>
    match out with
    | .error msg => done part (.error msg,none) sub (fun cfg hit => by
      have ref : Worker.source g cfg mode = _ := seen cfg hit
      change test g defs main mode profile cfg how = _
      rw [test,ref]
      rfl)
    | .ok answer =>
      let read := profiled (defs := defs) profile (C.Service.Body.Scheduling.matching main answer) how
      resume part (fun c h => smaller c (sub c h)) read (ok answer) fun last value holds fixed =>
        done last (.ok answer,value) (fun c h => sub c (holds c h)) (fun cfg hit => by
          have ref : Worker.source g cfg mode = _ := seen cfg (holds cfg hit)
          change test g defs main mode profile cfg how = _
          rw [test,ref]
          exact congrArg (Except.ok answer, ·) (fixed cfg hit))

def samples (answers : Responses g) (defs : Definitions) (main : C.Service.Wrapper) (mode := true) (profile : Profile := {}) (how : Starts := true) :
    Profiles {} (test g defs main mode profile (how := how)) [] :=
  sharedPrefix how defs main Worker.fuel profile.granularity (profiled profile (fun _ => false) how) {} (fun _ resume =>
    afterResponse answers mode (fun _ => accepts profile how) resume (fun _ h => h)
      (fun part value _ fixed => Profiles.single part value fixed)) []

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

private def checked (w : Wrapper.Image c.unit c.workers model.observe)
    (profiles : Profiles {} (test c.graph model.defs w.body model.observe profile (how := how)) []) :
    Result (Certificate c model profile how) := do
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

def check (answers : Responses c.graph) (w : Wrapper.Image c.unit c.workers model.observe) (profile : Profile) (how : Starts) :
    Result (Certificate c model profile how) :=
  checked w (samples answers model.defs w.body model.observe profile how)

def certify (c : Product p trusted opts) (model : Backend := backend c.unit) (profile : Profile := {}) (how : Starts := true) : Result (Certificate c model profile how) := do
  let w ← Wrapper.read c.unit c.workers model.observe
  check (responses c.graph) w profile how

/-- Response and history checks share every layer the strict probe
    accepts. Resume both at the frontier it rejected. A failed
    history cannot hide an order guarantee, or vice versa. -/
private def combined (answers : Responses c.graph) (w : Wrapper.Image c.unit c.workers model.observe) (watch : Monitor) :
    Profiles {} (fun cfg => (test c.graph model.defs w.body model.observe .fine cfg .either,
      examine model.defs cfg w.body (watch.goal model.defs) Worker.fuel .effect .either)) [] :=
  let initial := Profile.fine.independent (fun _ => false)
  sharedPrefix .either model.defs w.body Worker.fuel .effect (monitored (initial.both watch)) {} (fun domain resume =>
    resume domain (fun _ h => h) (monitored watch) (relaxRight (.refl _)) fun _ result smaller recorded =>
      afterResponse answers model.observe (profile := .fine) (fun _ => relaxLeft (accepts .fine .either))
        resume smaller fun part value sub same =>
          Profiles.single part (value,result) (fun cfg ok => Prod.ext (same cfg ok) (recorded cfg (sub cfg ok)))) []

def inspect (w : Wrapper.Image c.unit c.workers model.observe) (query : Inspection model.defs w.body α)
    (answers := responses c.graph) :
    Result (Certificate c model .fine .either) × α :=
  match query with
  | .ready x => (check answers w .fine .either,x)
  | .pending watch answer =>
    let rows := combined answers w watch
    (checked w (rows.map Prod.fst),answer Worker.fuel (decideWithin (rows.map Prod.snd)))

theorem inspect_history (w : Wrapper.Image c.unit c.workers model.observe) (query : Inspection model.defs w.body α)
    (answers := responses c.graph) :
    (inspect (c := c) (model := model) w query answers).2 = query.run Worker.fuel := by
  cases query with
  | ready => rfl
  | pending goal answer => exact congrArg (answer Worker.fuel) (Subsingleton.elim _ _)

end Vive.Compiler.Service.Worker.Schedules
