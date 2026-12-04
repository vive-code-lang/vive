-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Name
import ViveProofs.Scheduling.Admission.Dynamic.Script
import Vive.Core.Reference.Provider.Execution

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

namespace Virtual

/-- The proof interpreter makes conditional grants explicit as
    zero-operand calls. All other instructions and physical
    positions are those of the compiler-selected graph. -/
def service (key : String) : CheckedProc :=
  let q : CheckedProc := default
  {q with decl := {q.decl with name := key, nativeLeaf := some (.external key)}}

def insert (key : String) : IR.Instruction (Operation α β) → IR.Instruction (Operation α β)
  | .step .joinStart y n => .step (.call key [] [] []) y n
  | ins => ins

private def changeSite (key : String) (s : SSA.Site) := {s with instruction := insert key s.instruction}

private theorem lower (s : SSA.Site) : (changeSite key s).lower = insert key s.lower := by
  unfold SSA.Site.lower changeSite
  dsimp only
  cases s.instruction <;> try rfl
  case step op y n => cases op <;> first | rfl | (rename_i op; cases op <;> rfl)

def copy (key : String) (q : CheckedProc) :=
  let g := q.graph
  let sites := g.sites.mapIdx (fun i s => if q.decl.body[i]!.totalFork then s else changeSite key s)
  {q with graph := SSA.Graph.ofSites sites g.heads g.parameters g.values g.calls g.fixedInputs}

theorem copied (q : CheckedProc) (pc : Nat) : (copy key q).code[pc]? =
    if q.decl.body[pc]!.totalFork then q.code[pc]? else q.code[pc]?.map (insert key) := by
  simp only [copy,CheckedProc.code,SSA.Graph.frame_eq]
  change ((q.graph.sites.mapIdx (fun i s => if q.decl.body[i]!.totalFork then s else changeSite key s)).map SSA.Site.lower)[pc]? = _
  rw [Array.getElem?_map,Array.getElem?_mapIdx,Array.getElem?_map]
  cases q.graph.sites[pc]? <;> cases q.decl.body[pc]!.totalFork <;> simp [lower]

abbrev worker (p : Checked) := copy (symbol p)

def graph (p : Checked) :=
  let key := symbol p
  {p with procs := p.procs.map (copy key) ++ [service key]}

theorem find (p : Checked) (key : String) : (graph p).findProc? key =
    ((p.findProc? key).map (worker p)).or (if (service (symbol p)).decl.name == key then some (service (symbol p)) else none) := by
  rw [Checked.findProc?_eq,Checked.findProc?_eq]
  simp only [graph,List.find?_append,List.find?_map]
  simp only [List.find?]
  cases ((service (symbol p)).decl.name == key) <;> rfl

theorem selected (found : p.findProc? key = some q) : (graph p).findProc? key = some (worker p q) := by
  rw [find,found]; rfl

theorem resolves (found : Machine.findProc p key = .ok q) : Machine.findProc (graph p) key = .ok (worker p q) := by
  have hit : p.findProc? key = some q := by rw [Checked.findProc?_eq]; exact Provider.resolved found
  rw [Machine.findProc,selected hit]

theorem active (p : Checked) : Machine.findProc (graph p) (symbol p) = .ok (service (symbol p)) := by
  rw [Machine.findProc,find,vacant]
  have eq : (service (symbol p)).decl.name = symbol p := rfl
  simp [eq]

end Virtual

end ViveProofs.Scheduling.Admission.Dynamic
