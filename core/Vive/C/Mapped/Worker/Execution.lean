-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Parser
import Vive.C.Mapped.Worker.Scalars

/-! Execute the parsed C labels. A restricted pointer formal names
a caller cell for the duration of a call. The memory behind record
and sequence arguments stays read-only throughout this profile. -/
namespace Vive.C.Mapped.Body
open Vive.Core.IR (Arg)

def value (s : Cells) : Arg → Option Datum
  | .lit n => some (.word n)
  | .reg i => s i

def word (s : Cells) (x : Arg) : Option UInt64 := do
  let .word n ← value s x | none
  return n

def boolean (s : Cells) (i : Nat) : Option Bool := do
  let .flag b ← s i | none
  return b

/-- Scalar operations see the word and flag cells in the same worker frame. -/
def scalars (cells : Cells) : Scalar.Store := fun i =>
  match cells i with
  | some (.word w) => some ⟨.u64,some w.toNat,true⟩
  | some (.flag flag) => some ⟨.int,some (if flag then 1 else 0),true⟩
  | _ => none

def compare (cmp : Vive.Core.IR.Cmp) (a b : UInt64) : Bool :=
  match cmp with
  | .eq => a == b
  | .lt => a < b
  | .le => a ≤ b

def Expr.eval (m : Space) (s : Cells) (vs : Vars) (e : Expr) (helpers : Scalar.Helpers := .specified) : Option Datum :=
  match e with
  | .value x => Body.value s x
  | .fromFlag i => do
    let .flag b ← s i | none
    return .word (if b then 1 else 0)
  | .literal v => some (.flag v)
  | .different i j => do return .flag ((← boolean s i) != (← boolean s j))
  | .numeric term => do
    let n ← term.eval (values vs s) helpers
    return .word (Core.intWord n.val)
  | .field src access => do
    let .object ptr ← s src | none
    access.read m ptr
  | .length src => do return .word (← (← s src).length)
  | .item src e index => do
    let .sequence v ← s src | none
    e.load m v (← word s index)

def Test.eval (m : Space) (s : Cells) : Test → Option Bool
  | .cmp op a b => do return compare op (← word s a) (← word s b)
  | .flagEq i j => do return (← boolean s i) == (← boolean s j)
  | .equal i j => do
    let .text a ← s i | none
    let .text b ← s j | none
    m.equal a b

structure Point where
  label : String
  cells : Cells

def Block.execute (m : Space) (s : Cells) (vs : Vars) (b : Block) (helpers : Scalar.Helpers := .specified) : Option Point :=
  match b with
  | .jump l => some ⟨l,s⟩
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

def parseUnit (texts : List String) (types : Products := []) : Unit := texts.filterMap (fun t => Parser.parse t types)
def find (unit : Unit) (name : String) := unit.find? (·.name == name)

structure Saved where
  caller : Function
  cells : Cells
  call : Invocation

inductive State where
  | running (body : Function) (point : Point) (stack : List Saved)
  | returned (ok : Bool) (cells : Cells)
  | undefined

def Invocation.passed (call : Invocation) (s : Cells) : Cells := fun i =>
  (call.args[i]?).bind fun a => s a.slot

def Invocation.params (call : Invocation) (vs : Vars) :=
  call.args.map Actual.pointer = vs.map Variable.pointer ∧
    ((call.args.filter Actual.pointer).map Actual.slot).Nodup

instance : Decidable (Invocation.params call vs) := by unfold Invocation.params; infer_instance

def Invocation.form (call : Invocation) (f : Function) := call.params f.params

def Invocation.ready (call : Invocation) (s : Cells) :=
  ∀ arg ∈ call.args, arg.pointer = true ∨ (s arg.slot).isSome

instance : Decidable (Invocation.form a f) := by unfold Invocation.form; infer_instance
instance : Decidable (Invocation.ready a s) := by unfold Invocation.ready; infer_instance

def Invocation.referent (a : Invocation) (i : Nat) :=
  a.args.findIdx? fun v => v.pointer && v.slot == i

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

def step (m : Space) (defs : Unit) (w : Function) (x : Point) (stack : List Saved)
    (helpers : Scalar.Helpers := .specified) : State :=
  match w.fetch x.label with
  | some (.ret ok) => finish ok x.cells stack
  | some (.call args) => enter defs w x.cells args stack
  | some b =>
    match b.execute m x.cells w.vars helpers with
    | some next => .running w next stack
    | none => .undefined
  | none => .undefined

def run (m : Space) (defs : Unit) (fuel : Nat) (state : State) (helpers : Scalar.Helpers := .specified) : State :=
  match fuel,state with
  | n+1,.running w x ks => run m defs n (step m defs w x ks helpers) helpers
  | _,s => s

def start (defs : Unit) (name : String) (cells : Cells) : State :=
  match find defs name with
  | none => .undefined
  | some w => .running w ⟨w.entry,cells⟩ []

def invoke (m : Space) (texts : List String) (name : String) (cells : Cells) (fuel : Nat)
    (helpers : Scalar.Helpers := .specified) (types : Products := []) :=
  let defs := parseUnit texts types
  run m defs fuel (start defs name cells) helpers

end Vive.C.Mapped.Body
