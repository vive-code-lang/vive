-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Closure
import Vive.Compiler.Correspondence.Lexical.Execution

/-! Certify a family against an independently supplied lexical program.
    The verifier proposes a symbol for each logical key and supplies
    layout hints. Every accepted member has its exact source body and
    implements it at the selected symbol. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Checked CheckedProc Result)
open Core.Reference

structure Verifier (program : Program) where
  read : (key : String) → Result ({d // program key = some d} × (CheckedProc → Result Hints))
  calls : String → List String
  size : Nat

def Verifier.targets (fn : Surface.CheckedFunction) (resolve : String → Option String) :=
  (fn.exprs.toList.filterMap fun (_,info) => do
    let .procedure name ← info.call | none
    resolve name).eraseDups

private def required (verify : Verifier program) (graph : Checked) (symbol : String → String) (key : String) : List String :=
  match graph.findProc? (symbol key) with
  | some q =>
    let names := q.code.toList.filterMap fun i =>
      match i with
      | .step (.call n ..) .. => some n
      | _ => none
    if names.isEmpty then [] else (verify.calls key).filter (names.contains ∘ symbol)
  | none => []

private def discover (dependencies : String → List String) : Nat → List String → Std.HashSet String → List String
  | k+1,n::rest,seen =>
    let more := (dependencies n).filter (!seen.contains ·)
    n :: discover dependencies k (more ++ rest) (more.foldl Std.HashSet.insert seen)
  | _,_,_ => []

private def member (b : Family) (verify : Verifier b.program) (key : String) : Result (Member b key) := do
  let (⟨d,src⟩,hints) ← verify.read key
  match v : Machine.findProc b.graph (b.symbol key) with
  | .error why => throw why
  | .ok q =>
    if local_ : q.decl.nativeLeaf.isNone then
      let checked ← validate (← hints q) d.body q (b.imports d)
      return ⟨d,src,q,v,Option.isNone_iff_eq_none.mp local_,checked.down⟩
    throw "expected a local worker"

structure Validation (program : Program) (graph : Checked) (symbol : String → String) (root target : String) where
  members : List String
  entry : Member ⟨program,graph,symbol,members⟩ root
  selected : graph.findProc? target = some entry.proc
  closed : Family.Closed ⟨program,graph,symbol,members⟩

def Verifier.certify (verify : Verifier program) (graph : Checked) (symbol : String → String) (root target : String) :
    Result (Validation program graph symbol root target) := do
  let tail := (discover (required verify graph symbol) verify.size [root] (Std.HashSet.ofList [root])).tail
  let names := root :: tail
  let b := Family.mk program graph symbol names
  let one := member b verify
  let first ← one root
  if mapped : symbol root = target then
    let rest ← verifyAll (P := fun n => Nonempty (Member b n)) (fun key => do
      let m ← (one key).mapError (fun why => s!"{key}: {why}")
      return ⟨⟨m⟩⟩) tail
    have actual : graph.findProc? target = some first.proc := by
      have selected := first.selected
      change Machine.findProc graph (symbol root) = .ok first.proc at selected
      rw [mapped,Machine.findProc] at selected
      split at selected <;> cases selected; assumption
    return ⟨names,first,actual,List.forall_mem_cons.mpr ⟨⟨first⟩,rest.down⟩⟩
  throw s!"expected '{target}' to implement '{root}'"

namespace Validation

variable (cert : Validation program graph symbol root target)
/-- Every finite computation of the resolved program runs in the selected
    graph, under any provider, publishing the answer in its result place. -/
theorem forward (src : program.returns root args value) :
    ∃ slots, Provider.Execution graph policy oracle (start cert.entry.proc args) [] mem host
      (.returned value.isSome slots) mem host ∧ produced args.length cert.entry.profile.result value slots := by
  have arity := (Program.returns_iff cert.entry.body).mp src |>.1
  rw [arity]
  exact cert.entry.forward (world := (mem,host)) cert.closed src

/-- Every completed execution recovers a source computation. -/
theorem backward (count : args.length = cert.entry.profile.arity)
    (run : Provider.Execution graph policy oracle (start cert.entry.proc args) [] mem host stop final last) :
    ∃ v slots, program.returns root args v ∧ produced args.length cert.entry.profile.result v slots ∧
      stop = .returned v.isSome slots ∧ final = mem ∧ last = host := by
  obtain ⟨v,slots,src,out,ret,e⟩ := cert.entry.backward cert.closed count run
  exact ⟨v,slots,src,count.symm ▸ out,ret,Prod.mk.inj e⟩

/-- Exact agreement for all finite executions, including ordinary refusal. -/
theorem exec_iff (count : args.length = cert.entry.profile.arity) :
    program.returns root args value ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start cert.entry.proc args) [] mem = .ok (.returned value.isSome slots,mem) ∧
      slots[args.length]? = some (value.map Value.word) := by
  rw [count]; exact cert.entry.exec_iff cert.closed count

/-- The executable source interpreter produces an answer at some
    sufficient budget exactly when the compiled worker returns it. -/
theorem execute_iff (count : args.length = cert.entry.profile.arity) :
    (∃ fuel trace, program.execute fuel (some root) args = some (trace,value)) ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start cert.entry.proc args) [] mem = .ok (.returned value.isSome slots,mem) ∧
      slots[args.length]? = some (value.map Value.word) := by
  rw [←Program.execute_iff]
  exact cert.exec_iff count

end Validation

end Vive.Compiler.Correspondence.Lexical
