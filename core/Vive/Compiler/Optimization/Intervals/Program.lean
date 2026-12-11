-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Analysis.Indexed.Tables
import Vive.Compiler.Optimization.Intervals.Arguments

/-! A second forward analysis propagates ranges and known bits from
    physical call sites to worker entries. Position zero stands for
    the root with unrestricted inputs. -/
namespace Vive.Compiler.Optimization.Intervals.Program
open Core Reference
variable {g : Checked} {q f : CheckedProc} {root : String} {mode : Assumptions}

def names (graph : Checked) (root : String) := root :: graph.procs.map (·.decl.name)
def index (graph : Checked) (root name : String) := (names graph root).idxOf name
def lookup (graph : Checked) (root : String) (i : Nat) := (names graph root)[i]?.bind graph.findProc?

theorem named (hit : g.procs.find? (·.decl.name == name) = some q) :
    lookup g root (index g root name) = some q := by
  have eq := List.find?_some hit
  simp only [beq_iff_eq] at eq
  have member : name ∈ names g root :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,List.mem_of_find?_eq_some hit,eq⟩)
  simpa only [lookup,index,Analysis.ListCounts.at_index member,Option.some_bind,Checked.findProc?_eq] using hit

/-- Pass the same delayed local solution to every call in a worker visit. -/
private def forwardCall (target : String → Nat) (rows : Thunk (Option Table)) (pc : Nat) : Instr → Option (Nat × Row)
  | .step (.call name _ xs _) .. => do return (target name,parameters (← atPC rows.get pc) xs)
  | _ => none

private def outgoing (worker : Nat → Option CheckedProc) (target : String → Nat)
    (plan : Thunk CallFrame.Plan) (i : Nat) (args : Row) : List (Nat × Row) :=
  match worker i with
  | none => []
  | some proc =>
    let rows := Thunk.mk fun _ => solve plan proc args
    Analysis.Indexed.filterMapArray proc.code (forwardCall target rows)

abbrev sends (g : Checked) (root : String) := outgoing (lookup g root) (index g root)

inductive Call (g : Checked) (root : String) (mode : Assumptions) (policy : RunPolicy)
    : Nat → Slots → Nat → Slots → Prop where
  | via {q f : CheckedProc} (proc : lookup g root i = some q)
      (path : Provider.History g policy (mode.grant g) q start pc slots)
      (launch : Provider.LaunchPC q pc j) (site : q.code[j]? = some (.step (.call name ts xs ws) yes no))
      (given : prepareCall slots xs ws = .ok (some (actual,parents))) :
      Call g root mode policy i start (index g root name) (entrySlots f actual)

theorem called (h : Provider.Arrival g policy (mode.grant g) q initial f start)
    (entry : g.findProc? root = some q) :
    lookup g root (index g root f.decl.name) = some f ∧ Analysis.Visit (Call g root mode policy) initial (index g root f.decl.name) start := by
  induction h with
  | root =>
    rw [Checked.findProc?_eq] at entry
    have eq := List.find?_some entry
    simp only [beq_iff_eq] at eq
    rw [eq]
    refine ⟨named entry,?_⟩
    simpa only [index,names,List.idxOf_cons_self] using (Analysis.Visit.entry (step := Call g root mode policy) (initial := initial))
  | called _ path place site given found ih =>
    have eq := List.find?_some found
    simp only [beq_iff_eq] at eq
    rw [eq]
    exact ⟨named found,ih.2.next (.via ih.1 path place site given)⟩

private theorem member {q : CheckedProc} (hit : q.code[pc]? = some ins) : (ins,pc) ∈ q.code.toList.zipIdx :=
  List.mem_zipIdx_iff_getElem?.mpr (by simpa using hit)

theorem transmitted (h : Holds claims s) (step : Call g root mode policy i s j t) :
    ∃ fs, (j,fs) ∈ sends g root (Optimization.preserved g mode) i claims ∧ Holds fs t := by
  cases step with
  | via proc path source site given =>
    obtain ⟨facts,ok,valid⟩ := reached (launch path source) h
    refine ⟨_,?_,invoked valid given⟩
    rw [sends,outgoing,proc]
    refine List.mem_filterMap.mpr ⟨_,member site,?_⟩
    unfold forwardCall
    simp [Thunk.get,ok]

/-- Share both lookups across the worklist and the check of its final solution. -/
def inputs (g : Checked) (root : String) (plan : Thunk CallFrame.Plan) :=
  let order := names g root
  let names := order.toArray
  let positions := Analysis.Indexed.firstPositions order id
  let bodies := g.proceduresByName
  let worker := fun i => names[i]?.bind fun name => bodies[name]?
  let target := fun name => (positions[name]?).getD names.size
  propagate names.size [] (outgoing worker target plan)

private theorem inputs_eq (g : Checked) (root : String) (plan : Thunk CallFrame.Plan) :
    inputs g root plan = propagate (names g root).length [] (sends g root plan) := by
  unfold inputs sends lookup index
  simp only [Checked.proceduresByName_eq,Analysis.Indexed.firstPositions_eq,id_eq,List.size_toArray,
    List.getElem?_toArray,←List.findIdx_eq_getD_findIdx?,List.idxOf]

theorem arrivals (h : Provider.Arrival g policy (mode.grant g) q initial f start) (entry : g.findProc? root = some q) :
    ∃ args, atPC (inputs g root (Optimization.preserved g mode)) (index g root f.decl.name) = some args ∧ Holds args start := by
  rw [inputs_eq]
  cases found : propagate (names g root).length [] (sends g root (Optimization.preserved g mode))
  · exact ⟨[],rfl,empty start⟩
  · exact Analysis.closed_facts_on_visit (Intervals.closed found) (empty _) merged
      (fun valid step => transmitted valid step) (called h entry).2

/-- The outer option records whether any path enters the worker.
    Its local solution uses the entry facts common to all calls. -/
def localTable (g : Checked) (root : String) (plan : Thunk CallFrame.Plan) (q : CheckedProc)
    (entries := inputs g root plan) : Option (Option Table) :=
  (atPC entries (index g root q.decl.name)).map (solve plan q)

structure Incoming (g : Checked) (root : String) (mode : Assumptions) (q : CheckedProc) where
  table : Thunk (Option (Option Table))
  computed : table.get = localTable g root (Optimization.preserved g mode) q

/-- A batch of workers shares the preservation plan and program-wide entry
    solution. Each worker solves its local ranges only when a site needs them. -/
structure Tables (g : Checked) (root : String) (mode : Assumptions) where
  worker : (q : CheckedProc) → Incoming g root mode q

private def workerTable (g : Checked) (root : String) (plan : Thunk CallFrame.Plan)
    (entries : Thunk (Option Table)) (q : CheckedProc) :=
  Thunk.mk fun _ => localTable g root plan q entries.get

def tables (g : Checked) (root : String) (mode : Assumptions) : Tables g root mode :=
  let plan := Optimization.preserved g mode
  let entries := Thunk.mk fun _ => inputs g root plan
  ⟨fun q => ⟨workerTable g root plan entries q,rfl⟩⟩

def facts (g : Checked) (root : String) (mode : Assumptions) (q : CheckedProc) (pc : Nat) :=
  (localTable g root (Optimization.preserved g mode) q).bind (atPC · pc)

theorem visit (entry : g.findProc? root = some q)
    (arrived : Provider.Arrival g policy (mode.grant g) q initial f start)
    (path : Provider.History g policy (mode.grant g) f start pc slots) :
    ∃ fs, facts g root mode f pc = some fs ∧ Holds fs slots := by
  obtain ⟨args,enter,h⟩ := arrivals arrived entry
  obtain ⟨fs,site,valid⟩ := reached (visited path) h
  refine ⟨fs,?_,valid⟩
  simpa only [facts,localTable,enter,Option.map_some,Option.some_bind] using site

theorem decided (entry : g.findProc? root = some q)
    (arrived : Provider.Arrival g policy (mode.grant g) q initial f start)
    (path : Provider.History g policy (mode.grant g) f start pc slots)
    (known : (facts g root mode f pc).bind (fun fs => choose fs cmp a b) = some side)
    (x_ : readArg slots a = .ok x) (y_ : readArg slots b = .ok y) : cmp.eval x y = side := by
  obtain ⟨fs,hit,h⟩ := visit entry arrived path
  rw [hit,Option.some_bind] at known
  exact h.choose known x_ y_

end Vive.Compiler.Optimization.Intervals.Program
