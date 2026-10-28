import Vive.Values.FormalPlan
import Vive.Values.ScalarInputs.Preservation

namespace Vive.Values.ScalarInputs

/-- Scan the body once. Writes discard a formal, and calls record the positions
    that must retain it for the caller to use its input value. -/
private def wordRules (proc : CheckedProc) : FormalPlan.Rules := Id.run do
  let mut slots := (proc.decl.args.zipIdx.map fun (arg,i) =>
    if arg.ty == .word && eligible proc i then some ([] : List Formal) else none).toArray
  if slots.all Option.isNone then return []
  for instr in proc.code do
    match instr with
    | .step (.call name _ args windows) .. =>
      for (a,j) in args.zipIdx do
        if let some (some needs) := slots[a]? then
          slots := slots.set! a (if windows.any (·.position == j) then none else some ((name,j) :: needs))
    | .step op .. =>
      match written true op with
      | some changed =>
        for i in changed do slots := slots.setIfInBounds i none
      | none =>
        for i in [:slots.size] do
          if slots[i]!.isSome && !SlotUse.disjoint i op then slots := slots.set! i none
    | _ => pure ()
  return slots.toList.zipIdx.filterMap fun (needs,i) => needs.map (i,·)

def planFormals (plan : FormalPlan.Plan) : List Formal :=
  plan.flatMap fun (name,positions) => positions.map (name,·)

/-- Check the closed set with the same per-instruction rule used for named inputs. -/
def buildPlan (p : Checked) : FormalPlan.Plan :=
  let plan := FormalPlan.solve (p.procs.map fun proc => (proc.decl.name,wordRules proc))
  let formals := planFormals plan
  if formals.all (validates p formals) then plan else []

theorem buildPlan_closed (p : Checked) :
    (planFormals (buildPlan p)).all (validates p (planFormals (buildPlan p))) = true := by
  let plan := FormalPlan.solve (p.procs.map fun proc => (proc.decl.name,wordRules proc))
  let formals := planFormals plan
  by_cases kept : formals.all (validates p formals) = true
  · have same : buildPlan p = plan := if_pos kept
    rw [same]
    exact kept
  · have empty : buildPlan p = [] := if_neg kept
    rw [empty]
    rfl

end Vive.Values.ScalarInputs
