-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Signatures
import Vive.Source.Targets
import Vive.Core.Foreign.Parameters
import Vive.Core.IR.BodyFlow
import Vive.Core.IR.ProcInstance

/-! Apply link names to a checked graph while retaining every allocated
    operand, including those in unreachable calls. -/
namespace Vive.Compiler.Package
open Core

/-- An indirect call exchanging a handle has a package-local
    adapter. Other providers can remain in the caller's translation unit. -/
def suppliedLeaf (records : List Record) (d : Proc) : Option NativeLeaf :=
  if Foreign.needsOwnerAdapter records d then none else d.nativeLeaf

structure Assignment where
  name : String
  instance_ : ProcInstance
  symbol : String
  providers : List String
  materialized : Bool
  handles : List Ty

structure WorkerIndex where
  names : Std.HashMap String String := {}
  instances : Std.HashMap String ProcInstance := {}
  bindings : Std.HashMap String (List String) := {}
  concrete : Std.HashMap String String := {}
  definitions : List String := []
  published : List String := []
  handles : List Ty := []

def WorkerIndex.add (archive : Std.HashSet String) (index : WorkerIndex) (a : Assignment) : WorkerIndex :=
  { names := index.names.insert a.name a.symbol
    instances := index.instances.insert a.symbol a.instance_
    bindings := if a.providers.isEmpty then index.bindings else index.bindings.insert a.symbol a.providers
    concrete := if a.instance_.types.isEmpty then index.concrete.insert a.instance_.name a.symbol else index.concrete
    definitions := if a.materialized then a.symbol :: index.definitions else index.definitions
    handles := a.handles ++ index.handles
    published := if a.materialized && (archive.contains a.instance_.name || !a.handles.isEmpty) then
      a.symbol :: index.published else index.published }

def WorkerIndex.build (g : Checked) (resolve : CheckedProc → Option Assignment) (archive : Std.HashSet String) :=
  g.procs.foldl (init := {}) fun index q =>
    match resolve q with
    | some a => WorkerIndex.add archive index a
    | none => index

def WorkerIndex.change (index : WorkerIndex) (name : String) := index.names.getD name name

def renameCall (change : String → String) :
    IR.Instruction (Operation S W) → IR.Instruction (Operation S W)
  | .step (.call n ts args ws) yes no => .step (.call (change n) ts args ws) yes no
  | ins => ins

/-- Retarget the authored line at a call PC using the resolved callee.
    The same spelling in another source module may name a different worker. -/
def renameLine (change : String → String) (ins : Option Instr) (line : Line) : Line :=
  match ins with
  | some (.step (.call target ..) ..) =>
    {line with content := Id.run (Source.Targets.mapInstruction line.content fun _ => pure (change target))}
  | _ => line

def workerDecl (change : String → String) (q : CheckedProc) : Proc :=
  {q.decl with
    name := change q.decl.name
    body := if q.callSites.toOption.any (fun sites => sites.any fun (n,_) => change n != n) then
      q.decl.body.mapIdx fun pc line => renameLine change q.code[pc]? line
    else q.decl.body
    callback := if q.decl.nativeLeaf.isSome || q.decl.isMethod then
      q.decl.callback.map fun (n,ts) => (change n,ts)
    else q.decl.callback
    byteMap := q.decl.byteMap.map fun m => {m with mapper := change m.mapper}}

private def renameSite (change : String → String) (s : SSA.Site) : SSA.Site :=
  if s.instruction matches .step (.call ..) .. then
    {s with instruction := renameCall change s.instruction}
  else s

private theorem lower_rename (f : String → String) (s : SSA.Site) :
    (renameSite f s).lower = renameCall f s.lower := by
  rcases s with ⟨ins,homes,returns,results⟩
  cases ins <;> try rfl
  rename_i op y n
  cases op <;> try rfl
  case destination op | object op | host op | protocol op | bank op => cases op <;> rfl

/-- A leaf keeps its graph and cached indices. Otherwise retarget every
    call, including unreachable ones, while retaining allocated operands. -/
def renameWorker (change : String → String) (sigs : SSA.Signatures) (q : CheckedProc) : CheckedProc :=
  let g := q.graph
  let graph := if q.code.all (fun ins => !(ins matches .step (.call ..) ..)) then g.withCalls sigs else
    let sites := g.sites.map (renameSite change)
    let frame := g.frame.map (renameCall change)
    have lowered : frame = sites.map SSA.Site.lower := by
      simp only [frame,sites,g.frame_eq,Array.map_map]
      congr 1
      exact funext fun s => (lower_rename change s).symm
    SSA.Graph.allocated sites frame lowered g.heads g.parameters g.values sigs g.fixedInputs
  {q with decl := workerDecl change q, graph}

theorem renameWorker_code (f : String → String) (sigs : SSA.Signatures) (q : CheckedProc) :
    (renameWorker f sigs q).code = q.code.map (renameCall f) := by
  simp only [renameWorker]
  split
  · rename_i keep
    change q.code = q.code.map (renameCall f)
    refine (Array.map_id q.code).symm.trans (Array.map_congr_left ?_)
    intro ins hit
    have same := Array.all_eq_true_iff_forall_mem.mp keep ins hit
    unfold renameCall
    split <;> simp_all
  · rfl

def WorkerIndex.signatures (index : WorkerIndex) (g : Checked) :=
  SSA.signatures <| g.procs.map fun q => {q.decl with name := index.change q.decl.name}

def WorkerIndex.rename (index : WorkerIndex) (g : Checked) : Checked :=
  let change := index.change
  let sigs := index.signatures g
  -- Every call has its selected target. An authored dispatch key can
  -- share a spelling with a newly installed object symbol.
  {g with
    methods := []
    procs := g.procs.map (renameWorker change sigs)
    residentEdits := g.residentEdits.map fun (n,e) => (change n,{e with target := change e.target})}

structure Workers where
  graph : Checked
  byName : Std.HashMap String CheckedProc
  byName_eq : ∀ n, byName[n]? = graph.findProc? n
  index : WorkerIndex
  named : List (ProcInstance × String)

def Workers.root (workers : Workers) (n : String) := workers.index.concrete[n]!

def Workers.reads (workers : Workers) :=
  if workers.named.isEmpty then workers.index.names.toList.map Prod.fst
  else (Std.HashSet.ofList (workers.named.map (·.1.name))).toList

end Vive.Compiler.Package
