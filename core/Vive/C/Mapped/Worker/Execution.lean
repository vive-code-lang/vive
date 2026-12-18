-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Parser
import Vive.C.Mapped.Worker.Loop

/-! Execute the parsed C labels. A restricted pointer formal names
a caller cell for the duration of a call. The memory behind record
and sequence arguments stays read-only throughout this profile. -/
namespace Vive.C.Mapped.Body
open Vive.Core.IR (Arg)

def Block.execute (m : Space) (s : Cells) (vs : Vars) (b : Block) (helpers : Scalar.Helpers := .specified) (loops : LoopHelpers := .standard) : Option Point :=
  match b with
  | .ordered r entry => r.execute entry m s vs helpers loops
  | .guarded r cold hot => do
    if (← r.gate.select s loops).isSome then hot.execute m s vs helpers loops else cold.execute m s vs helpers loops
  | .jump l => some ⟨l,s⟩
  | .extract src first ids next miss => do
    let .tagged tag start fields ← s src | none
    match miss.filter (fun test => tag != test.1) with
    | some (_,no) => return ⟨no,s⟩
    | none =>
      guard (first == start && ids.length == fields.length)
      return ⟨next,scatter s ids fields⟩
  | .inject dst tag first ids next => do
    return ⟨next,put s dst (.tagged tag first (← ids.mapM s))⟩
  | .product op next => do return ⟨next,← op.run s⟩
  | .fragment f => do
    let result ← f.exec vs.address (physical vs s) helpers
    return ⟨result.label,recover s result.store⟩
  | .assign d e next => do return ⟨next,put s d (← e.eval m s vs helpers)⟩
  | .branch b y n => do return ⟨if ← b.eval m s then y else n,s⟩
  | .get d src e at_ y n => do
    let .sequence v ← s src | none
    let idx ← word s at_
    if !(idx < v.count) then return ⟨n,s⟩
    return ⟨y,put s d (← e.load m v idx)⟩
  | _ => none

abbrev Unit := List Function

def parseUnit (texts : List String) (types : Products := {}) : Unit := texts.filterMap (fun t => Parser.parse t types)
def find (unit : Unit) (name : String) := unit.find? (·.name == name)

structure Saved where
  caller : Function
  cells : Cells
  call : Invocation

inductive State where
  | running (body : Function) (point : Point) (stack : List Saved)
  | returned (ok : Bool) (cells : Cells)
  | undefined
  | trapped

def Invocation.passed (call : Invocation) (s : Cells) : Cells := fun i =>
  (call.args[i]?).bind fun a => s a.slot

def Invocation.params (call : Invocation) (vs : Vars) :=
  call.args.map Actual.pointer = vs.map Variable.pointer ∧
    ((call.args.filter Actual.writes).map Actual.slot).Nodup

instance : Decidable (Invocation.params call vs) := by unfold Invocation.params; infer_instance

def Invocation.form (call : Invocation) (f : Function) := call.params f.params

def Invocation.ready (call : Invocation) (s : Cells) :=
  ∀ arg ∈ call.args, arg.writes = true ∨ (s arg.slot).isSome

instance : Decidable (Invocation.form a f) := by unfold Invocation.form; infer_instance
instance : Decidable (Invocation.ready a s) := by unfold Invocation.ready; infer_instance

def Invocation.referent (a : Invocation) (i : Nat) :=
  a.args.findIdx? fun v => v.writes && v.slot == i

def Invocation.restore (a : Invocation) (caller returned : Cells) : Cells := fun i =>
  match a.referent i with
  | none => caller i
  | some j => returned j

def finish (ok : Bool) (s : Cells) : List Saved → State
  | [] => .returned ok s
  | k::ks => .running k.caller ⟨if ok then k.call.yes else k.call.no,k.call.restore k.cells s⟩ ks

def enter (defs : Unit) (w : Function) (s : Cells) (call : Invocation) (stack : List Saved) : State :=
  match find defs call.symbol with
  | none => .undefined
  | some f =>
    if call.form f ∧ call.ready s then
      .running f ⟨f.entry,call.passed s⟩ (⟨w,s,call⟩ :: stack)
    else .undefined

def handles (w : Function) (call : Invocation) :=
  (call.fault?.bind w.fetch).any (· matches .negative ..)

/-- A negative status propagates only along signed handlers ending
    in a checked negative return. There are no live result cells. -/
def unwind : List Saved → State
  | [] => .trapped
  | k::ks => if handles k.caller k.call then unwind ks else .undefined

def step (m : Space) (defs : Unit) (w : Function) (x : Point) (stack : List Saved)
    (helpers : Scalar.Helpers := .specified) (loops : LoopHelpers := .standard) : State :=
  match w.fetch x.label with
  | some (.negative _) => unwind stack
  | some (.ret ok) => finish ok x.cells stack
  | some (.call args) => enter defs w x.cells args stack
  | some b =>
    match b.execute m x.cells w.vars helpers loops with
    | some next => .running w next stack
    | none => .undefined
  | none => .undefined

def run (m : Space) (defs : Unit) (fuel : Nat) (state : State) (helpers : Scalar.Helpers := .specified) (loops : LoopHelpers := .standard) : State :=
  match fuel,state with
  | n+1,.running w x ks => run m defs n (step m defs w x ks helpers loops) helpers loops
  | _,s => s

def start (defs : Unit) (name : String) (cells : Cells) : State :=
  match find defs name with
  | none => .undefined
  | some w => .running w ⟨w.entry,cells⟩ []

def invoke (m : Space) (texts : List String) (name : String) (cells : Cells) (fuel : Nat)
    (helpers : Scalar.Helpers := .specified) (types : Products := {}) (loops : LoopHelpers := .standard) :=
  let defs := parseUnit texts types
  run m defs fuel (start defs name cells) helpers loops

end Vive.C.Mapped.Body
