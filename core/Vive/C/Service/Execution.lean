-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Frame

/-! The parsed main selects its preflight checks, provides zeroed
slots and fresh banks, then handles status, publication and disposal. -/
namespace Vive.C.Service

inductive InitialSlot where
  | word (bits : UInt64)
  | owner
  deriving DecidableEq

def TypeName.zero : TypeName → InitialSlot
  | .word => .word 0
  | .owner => .owner

structure Inputs where
  call : Invocation
  slots : List InitialSlot
  rows : List Row
  channel : Option (Bool × Bool)
  deriving DecidableEq

def Wrapper.input (w : Wrapper) : Inputs :=
  ⟨w.call,w.arguments.map (·.ty.zero),Row.initial w.initial,w.channel⟩

def Success.read (code : Int) : Success → Bool
  | .positive => decide (0 < code)
  | .nonzero => code != 0

def Exit.code (ok : Bool) : Exit → Int
  | .zero => 0
  | .status => if ok then 0 else 1

structure Finished where
  answer : Response
  rows : List Row

def Wrapper.finish (p : Wrapper) (w : Worker) : Except String Finished := do
  let rows := if p.call.banks.isSome then w.rows else Row.initial p.initial
  if let some steps := p.fault then
    if w.status < 0 then return ⟨.failure,← steps.foldlM Cleanup.execute rows⟩
  let ok := p.test.read w.status
  let (reply,rows) ← match p.disclosure with
    | none => pure (none,rows)
    | some d => do
      let result ← d.read w rows ok
      pure (some result,dispose result.rows)
  return ⟨⟨p.exit.code ok,reply⟩,← p.cleanup.foldlM Cleanup.execute rows⟩

abbrev Implementation := Inputs → Except String Worker

def Wrapper.execute (p : Wrapper) (valid environment : Bool) (body : Implementation) : Except String Response := do
  unless valid && (!p.environment || environment) do return .failure
  let reply ← body p.input
  return (← p.finish reply).answer

variable {environment : Bool} {body : Implementation}

theorem Wrapper.refused (p : Wrapper) (denied : valid = false ∨ p.environment = true ∧ environment = false) :
    p.execute valid environment body = .ok .failure := by
  rcases denied with rfl | ⟨e,rfl⟩ <;> simp [execute, *,pure,Except.pure]

theorem Wrapper.ran (p : Wrapper) (allowed : p.environment = false ∨ environment = true) (done : body p.input = .ok w) :
    p.execute true environment body = (p.finish w).map Finished.answer := by
  rcases allowed with h | h <;> simp [execute,h,done,bind,Except.bind,pure,Except.pure]
  all_goals cases p.finish w <;> rfl

end Vive.C.Service
