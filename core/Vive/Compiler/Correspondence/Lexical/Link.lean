-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical
import Vive.Compiler.Correspondence.Lexical.Closure
import Vive.Compiler.Correspondence.Lexical.Execution
import Vive.Compiler.Correspondence.Sources

/-! Read a lexical program from retained source definitions. Discovering
    members uses the selected call targets as hints. Acceptance checks
    each body and closes all imports used by its derivation. The source
    relation depends solely on the catalog and its resolved names. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Checked CheckedProc Result)
open Core.Reference

private structure Original (catalog : Catalog) (key : String) where
  source : Expression.Source
  retained : catalog.retained key = .ok (.value source)
  proc : Procedure
  reading : Procedure.read source.types source.fn = .ok proc

private def original (catalog : Catalog) (key : String) : Result (Original catalog key) := do
  match h : catalog.retained key with
  | .error why => throw why
  | .ok (.framed _) => throw "expected a retained value procedure"
  | .ok (.value c) =>
    if c.adapter?.isSome then throw "generated adapter requires its own interpretation"
    match r : Procedure.read c.types c.fn with
    | .error why => throw why
    | .ok proc => return ⟨c,h,proc,r⟩

private def Original.definition (o : Original c k) : Definition := ⟨o.proc,(o.source.names[·]?)⟩

def Program.read (catalog : Catalog) : Program :=
  fun key => (original catalog key).toOption.map Original.definition

theorem Program.retained (read : Program.read catalog key = some d) :
    ∃ source, catalog.retained key = .ok (.value source) ∧ Procedure.read source.types source.fn = .ok d.body ∧
      d.resolve = (source.names[·]?) := by
  cases r : original catalog key <;> simp [Program.read,r,Except.toOption] at read
  rename_i src
  cases read
  exact ⟨src.source,src.retained,src.reading,rfl⟩

def physical (named : Selection.Names) (key : String) := (Selection.symbolOf named ⟨key,[]⟩).getD key

def family (catalog : Catalog) (graph : Checked) (named : Selection.Names) (members : List String) : Family :=
  ⟨Program.read catalog,graph,physical named,members⟩

private def required (catalog : Catalog) (graph : Checked) (named : Selection.Names) (key : String) : List String :=
  match catalog.retained key, graph.findProc? (physical named key) with
  | .ok (.value c), some q =>
    let names := q.code.toList.filterMap fun i =>
      match i with
      | .step (.call n ..) .. => some n
      | _ => none
    if names.isEmpty then [] else
      (c.fn.exprs.toList.filterMap fun (_,info) => do
        let .procedure n ← info.call | none
        let logical ← c.names[n]?
        if names.contains (physical named logical) then some logical else none).eraseDups
  | _, _ => []

private def discover (dependencies : String → List String) : Nat → List String → Std.HashSet String → List String
  | k+1,n::rest,seen =>
    let more := (dependencies n).filter (!seen.contains ·)
    n :: discover dependencies k (more ++ rest) (more.foldl Std.HashSet.insert seen)
  | _,_,_ => []

private def member (catalog : Catalog) (graph : Checked) (named : Selection.Names) (names : List String) (key : String) :
    Result (Member (family catalog graph named names) key) := do
  let b := family catalog graph named names
  match h : original catalog key, v : Machine.findProc graph (physical named key) with
  | .error why, _ | _, .error why => throw why
  | .ok o, .ok q =>
    if local_ : q.decl.nativeLeaf = none then
      let checked ← validate (← hints o.source q) o.proc q (b.imports o.definition)
      return ⟨o.definition,by simp [family,Program.read,h,Except.toOption],q,v,local_,checked.down⟩
    throw "expected a local worker"

structure ProgramCertificate (catalog : Catalog) (graph : Checked) (named : Selection.Names) (root : String) where
  members : List String
  entry : Member (family catalog graph named members) root
  selected : graph.findProc? root = some entry.proc
  closed : (family catalog graph named members).Closed

def certifyProgram (catalog : Catalog) (graph : Checked) (named : Selection.Names) (root : String) :
    Result (ProgramCertificate catalog graph named root) := do
  let tail := (discover (required catalog graph named) catalog.bodies.size [root] (Std.HashSet.ofList [root])).tail
  let names := root :: tail
  let b := family catalog graph named names
  let one := member catalog graph named names
  let first ← one root
  if mapped : physical named root = root then
    let rest ← verifyAll (P := fun n => Nonempty (Member b n)) (fun key => do
      let m ← (one key).mapError (fun why => s!"{key}: {why}")
      return ⟨⟨m⟩⟩) tail
    have actual : graph.findProc? root = some first.proc := by
      have selected := first.selected
      change Machine.findProc graph (physical named root) = .ok first.proc at selected
      rw [mapped,Machine.findProc] at selected
      split at selected <;> cases selected; assumption
    return ⟨names,first,actual,List.forall_mem_cons.mpr ⟨⟨first⟩,rest.down⟩⟩
  throw s!"expected '{root}' to be its root symbol"

namespace ProgramCertificate

variable (cert : ProgramCertificate catalog graph named root)

theorem retained :
    ∃ source, catalog.retained root = .ok (.value source) ∧
      Procedure.read source.types source.fn = .ok cert.entry.defn.body ∧
      cert.entry.defn.resolve = (source.names[·]?) := Program.retained cert.entry.body

/-- Every finite computation of the resolved program runs in the selected
    graph, under any provider, publishing the answer in its result place. -/
theorem forward (src : (Program.read catalog).returns root args value) :
    ∃ slots, Provider.Execution graph policy oracle (start cert.entry.proc args) [] mem host
      (.returned value.isSome slots) mem host ∧ produced args.length cert.entry.profile.result value slots := by
  have arity := (Program.returns_iff cert.entry.body).mp src |>.1
  rw [arity]
  exact cert.entry.forward (world := (mem,host)) cert.closed src

/-- Every completed execution recovers a source computation. -/
theorem backward (count : args.length = cert.entry.profile.arity)
    (run : Provider.Execution graph policy oracle (start cert.entry.proc args) [] mem host stop final last) :
    ∃ v slots, (Program.read catalog).returns root args v ∧ produced args.length cert.entry.profile.result v slots ∧
      stop = .returned v.isSome slots ∧ final = mem ∧ last = host := by
  obtain ⟨v,slots,src,out,ret,e⟩ := cert.entry.backward cert.closed count run
  exact ⟨v,slots,src,count.symm ▸ out,ret,Prod.mk.inj e⟩

/-- Exact agreement for all finite executions, including ordinary refusal. -/
theorem exec_iff (count : args.length = cert.entry.profile.arity) :
    (Program.read catalog).returns root args value ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start cert.entry.proc args) [] mem = .ok (.returned value.isSome slots,mem) ∧
      slots[args.length]? = some (value.map Value.word) := by
  rw [count]; exact cert.entry.exec_iff cert.closed count

/-- The executable source interpreter produces an answer at some
    sufficient budget exactly when the compiled worker returns it. -/
theorem execute_iff (count : args.length = cert.entry.profile.arity) :
    (∃ fuel trace, (Program.read catalog).execute fuel (some root) args = some (trace,value)) ↔ ∃ fuel slots,
      Machine.exec graph policy fuel (start cert.entry.proc args) [] mem = .ok (.returned value.isSome slots,mem) ∧
      slots[args.length]? = some (value.map Value.word) := by
  rw [←Program.execute_iff]
  exact cert.exec_iff count

end ProgramCertificate

end Vive.Compiler.Correspondence.Lexical
