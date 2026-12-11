-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallTargets
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Lexical.Closure
import Vive.Compiler.Correspondence.Lexical.Execution

/-! Certify a family against an independently supplied lexical program.
    The verifier proposes a symbol for each logical key and supplies
    layout hints. Every accepted member has its exact source body and
    implements it at the selected symbol. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Checked CheckedProc Result)
open Core.Reference

structure Verifier {α : Type} (program : String → Option α) where
  read : (key : String) → Result ({d // program key = some d} × (CheckedProc → Result Hints))
  calls : String → List String
  size : Nat
  plans : Conventions := Convention.uniform

def Verifier.targets (fn : Surface.CheckedFunction) (resolve : String → Option String) :=
  (fn.exprs.toList.filterMap fun (_,info) => do
    let .procedure name ← info.call | none
    resolve name).eraseDups

private def discover (dependencies : String → List String) : Nat → List String → Std.HashSet String → List String
  | k+1,n::rest,seen =>
    -- Charge the worker count once per name, even for repeated calls in one body.
    let (more, queued) := (dependencies n).foldl (fun (fresh, visited) child =>
      if visited.contains child then (fresh, visited)
      else (child :: fresh, visited.insert child)) ([], seen)
    n :: discover dependencies k (more.reverse ++ rest) queued
  | _,_,_ => []

private def targetsOf (graph : Checked) (name : String) :=
  (graph.findProc? name).elim [] CheckedProc.callTargets

private def required {program : String → Option α} (verify : Verifier program)
    (graph : Checked) (symbol : String → String) (key : String) : List String := Id.run do
  let direct := targetsOf graph (symbol key)
  if direct.isEmpty then return []
  let wanted := verify.calls key
  if wanted.all (direct.contains ∘ symbol) then return wanted
  let descend := fun name => if wanted.any (fun k => symbol k == name) then [] else targetsOf graph name
  let reached := discover descend graph.procs.length direct.eraseDups (Std.HashSet.ofList direct)
  return wanted.filter (reached.contains ∘ symbol)

def Verifier.tail {program : String → Option α} (verify : Verifier program) (graph : Checked)
    (symbol : String → String) (root : String) :=
  (discover (required verify graph symbol) verify.size [root] (Std.HashSet.ofList [root])).tail

def Verifier.worker (graph : Checked) (name : String) :
    Result {q // Machine.findProc graph name = .ok q ∧ q.decl.nativeLeaf = none} := do
  match Machine.findProc graph name with
  | .error why => throw why
  | .ok q =>
    if local_ : q.decl.nativeLeaf.isNone then return ⟨q,rfl,Option.isNone_iff_eq_none.mp local_⟩
    throw "expected a local worker"

theorem Verifier.selected {graph : Checked} (found : Machine.findProc graph name = .ok proc) :
    graph.findProc? name = some proc := by
  simp only [Machine.findProc] at found
  split at found <;> cases found; assumption

def Verifier.group {M : String → Type} (check : (key : String) → Result (M key)) (root : String) (tail : List String) :
    Result {_m : M root // ∀ key ∈ root::tail, Nonempty (M key)} := do
  let m ← check root
  let rest ← Certification.all (P := fun k => Nonempty (M k)) (fun k => do
    let v ← (check k).mapError (fun why => s!"{k}: {why}")
    return ⟨⟨v⟩⟩) tail
  return ⟨m,List.forall_mem_cons.mpr ⟨⟨m⟩,rest.down⟩⟩

private def member (b : Family) (verify : Verifier b.program) (key : String) : Result (Member b key) := do
  let (⟨d,src⟩,hints) ← verify.read key
  let ⟨q,sym,internal⟩ ← Verifier.worker b.graph (b.symbol key)
  let checked ← validate (← hints q) d.body q (b.imports d)
  return ⟨d,src,q,sym,internal,checked.down⟩

/-- The scalar interface exposes a singleton result and one word per
    formal. The vector interface exposes every component of each value. -/
inductive Interface where
  | scalar
  | vector

def Interface.fits (p : Procedure) : Interface → Prop
  | .scalar => p.arity = p.params.length ∧ p.result.width = 1
  | .vector => True

instance : Decidable (Interface.fits p form) := by cases form <;> unfold Interface.fits <;> infer_instance

structure Validation (program : Program) (graph : Checked) (symbol : String → String) (root target : String)
    (form := Interface.scalar) where
  members : List String
  entry : Member ⟨program,graph,symbol,members⟩ root
  formOk : form.fits entry.defn.body
  selected : graph.findProc? target = some entry.proc
  closed : Family.Closed ⟨program,graph,symbol,members⟩

def Verifier.certify {program : Program} (verify : Verifier program) (graph : Checked) (symbol : String → String) (root target : String)
    (form := Interface.scalar) : Result (Validation program graph symbol root target form) := do
  let tail := verify.tail graph symbol root
  let names := root :: tail
  let b := Family.mk program graph symbol names
  let ⟨first,closed⟩ ← Verifier.group (member b verify) root tail
  if mapped : symbol root = target then
    if h : form.fits first.defn.body then
      return ⟨names,first,h,mapped ▸ Verifier.selected first.selected,closed⟩
    throw "expected a scalar calling interface"
  throw s!"expected '{target}' to implement '{root}'"

namespace Validation

variable (cert : Validation program graph symbol root target form)

theorem width : resultWidth cert.entry.proc = cert.entry.profile.result.width := cert.entry.valid.abi.width

/-- Every finite computation of the resolved program runs in the selected
    graph, under any provider, publishing the answer in its result places. -/
theorem produce (src : program.produces root args value) :
    ∃ slots, Provider.Execution graph policy oracle (start cert.entry.proc args cert.entry.profile.result.width) [] mem host
      (.returned value.isSome slots) mem host ∧ published args.length cert.entry.profile.result value slots := by
  have arity := (Program.produces_iff cert.entry.body).mp src |>.1
  rw [arity]
  exact cert.entry.forward (world := (mem,host)) cert.closed src

/-- Every completed execution recovers a source computation. -/
theorem observe (count : args.length = cert.entry.profile.arity)
    (run : Provider.Execution graph policy oracle (start cert.entry.proc args cert.entry.profile.result.width) [] mem host stop final last) :
    ∃ v slots, program.produces root args v ∧ published args.length cert.entry.profile.result v slots ∧
      stop = .returned v.isSome slots ∧ final = mem ∧ last = host := by
  obtain ⟨v,slots,src,out,ret,e⟩ := cert.entry.backward cert.closed count run
  exact ⟨v,slots,src,count.symm ▸ out,ret,Prod.mk.inj e⟩

/-- Exact agreement for all finite executions, including ordinary refusal. -/
theorem emits_iff (count : args.length = cert.entry.profile.arity) :
    program.produces root args value ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start cert.entry.proc args cert.entry.profile.result.width) [] mem = .ok (.returned value.isSome slots,mem) ∧
      emitted args.length cert.entry.profile.result.width value slots := by
  rw [count]; exact cert.entry.exec_iff cert.closed count

/-- The executable source interpreter produces an answer at some
    sufficient budget exactly when the compiled worker returns it. -/
theorem evaluate_iff (count : args.length = cert.entry.profile.arity) :
    (∃ fuel trace, program.evaluate fuel (some root) args = some (trace,value)) ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start cert.entry.proc args cert.entry.profile.result.width) [] mem = .ok (.returned value.isSome slots,mem) ∧
      emitted args.length cert.entry.profile.result.width value slots := by
  rw [←Program.evaluate_iff]
  exact cert.emits_iff count

variable (cert : Validation program graph symbol root target)

theorem single : cert.entry.profile.result.width = 1 := cert.formOk.2

theorem forward (src : program.returns root args value) :
    ∃ slots, Provider.Execution graph policy oracle (start cert.entry.proc args) [] mem host
      (.returned value.isSome slots) mem host ∧ produced args.length cert.entry.profile.result value slots := by
  obtain ⟨slots,ran,out⟩ := cert.produce (policy := policy) (oracle := oracle) (mem := mem) (host := host)
    (value := Packet.atom value) src
  rw [cert.single,Packet.atom_isSome] at ran
  exact ⟨slots,ran,(published_atom cert.single).mp out⟩

theorem backward (count : args.length = cert.entry.profile.arity)
    (run : Provider.Execution graph policy oracle (start cert.entry.proc args) [] mem host stop final last) :
    ∃ v slots, program.returns root args v ∧ produced args.length cert.entry.profile.result v slots ∧
      stop = .returned v.isSome slots ∧ final = mem ∧ last = host := by
  rw [show start cert.entry.proc args = start cert.entry.proc args cert.entry.profile.result.width by rw [cert.single]] at run
  obtain ⟨v,slots,src,out,ret,same⟩ := cert.observe count run
  have one : emitted args.length 1 v slots := by rw [←cert.single]; exact out.1
  obtain ⟨x,rfl⟩ := one.one
  rw [Packet.atom_isSome] at ret
  exact ⟨x,slots,src,(published_atom cert.single).mp out,ret,same⟩

theorem exec_iff (count : args.length = cert.entry.profile.arity) :
    program.returns root args value ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start cert.entry.proc args) [] mem = .ok (.returned value.isSome slots,mem) ∧
      slots[args.length]? = some (value.map Value.word) := by
  have h := cert.emits_iff (value := Packet.atom value) (policy := policy) (mem := mem) count
  simpa only [Program.returns,cert.single,Packet.atom_isSome,emitted_atom] using h

theorem execute_iff (count : args.length = cert.entry.profile.arity) :
    (∃ fuel trace, program.execute fuel (some root) args = some (trace,value)) ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start cert.entry.proc args) [] mem = .ok (.returned value.isSome slots,mem) ∧
      slots[args.length]? = some (value.map Value.word) := by
  rw [←Program.execute_iff]
  exact cert.exec_iff count

end Validation

end Vive.Compiler.Correspondence.Lexical
