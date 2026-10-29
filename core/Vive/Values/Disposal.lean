import Vive.Values.Instantiation

namespace Vive.Values

/-- A faulting call transfers its actuals to the callee. The other live
    slots of the suspended caller will be destroyed during unwinding. -/
def Instr.faultArgs (faulty : List String) : Instr → Option (List Nat)
  | .fault | .step (.hash ..) .. => some []
  | .step (.equal a b) .. | .step (.compareKeys _ a b) .. => if a == b then none else some []
  | .step (.call name _ args _) .. => if faulty.contains name then some args else none
  | _ => none

private inductive FaultSite where
  | direct
  | call (callee : String)

/-- Key derivation may introduce a fault before specialization. After
    lowering, only real faults and calls that can reach them remain. -/
def Checked.faultingProcs (p : Checked) : Result (List String) := do
  let mut faulty := []
  let mut calls := []
  for proc in p.procs do
    let name := proc.decl.name
    let sites ← proc.filterMapReachable fun ins _ => match ins with
      | .step (.call callee ..) .. => some (FaultSite.call callee)
      | _ => if (ins.faultArgs []).isSome then some .direct else none
    for site in sites do
      match site with
      | .direct => faulty := name :: faulty
      | .call callee => calls := (name, callee) :: calls
  for _ in p.procs do
    let before := faulty.length
    for (caller, callee) in calls do
      if faulty.contains callee && !faulty.contains caller then faulty := caller :: faulty
    if before == faulty.length then break
  return faulty

private abbrev Requirements := List (String × List String)

namespace Disposal

/-- The disposal sites in a procedure contribute the permissions needed on
    its caller's type arguments. Concrete obligations cannot contribute one. -/
def requirements (records : List Record) : List (String × Ty) → Result (List String)
  | [] => .ok []
  | (loc, t) :: rest => match t.dropParams records with
    | none => .error s!"{loc}: '{t.spelling}' has no implicit disposer. Consume or transfer the resource first."
    | some params => match requirements records rest with
      | .error msg => .error msg
      | .ok later => .ok (params ++ later)

theorem requirements_sound (accepted : requirements records sites = .ok permitted)
    (selected : (loc, t) ∈ sites) :
    ∃ needed, t.dropParams records = some needed ∧ ∀ n ∈ needed, n ∈ permitted := by
  induction sites generalizing permitted with
  | nil => simp at selected
  | cons site rest ih =>
    obtain ⟨headLoc, headTy⟩ := site
    cases head : headTy.dropParams records with
    | none => simp [requirements, head] at accepted
    | some first =>
      cases tail : requirements records rest with
      | error msg => simp [requirements, head, tail] at accepted
      | ok later =>
        have same : first ++ later = permitted := by simpa [requirements, head, tail] using accepted
        subst permitted
        rcases List.mem_cons.mp selected with here | after
        · cases here
          exact ⟨first, head, fun _ hn => List.mem_append.mpr (.inl hn)⟩
        · obtain ⟨deps, ok, contain⟩ := ih tail after
          exact ⟨deps, ok, fun n hn => List.mem_append.mpr (.inr (contain n hn))⟩

/-- A bounded search accepts only a fixed point, even if its fuel is too small. -/
def close [DecidableEq α] (step : α → Result α) : Nat → α → Result α
  | 0, _ => .error "disposal requirements did not converge"
  | fuel + 1, old => match step old with
    | .error message => .error message
    | .ok next => if next = old then .ok old else close step fuel next

theorem close_fixed [DecidableEq α] {step : α → Result α} {fuel : Nat}
    (result : close step fuel seed = .ok final) : step final = .ok final := by
  induction fuel generalizing seed with
  | zero => cases result
  | succ fuel ih =>
    cases computed : step seed with
    | error message => simp [close, computed] at result
    | ok next =>
      by_cases fixed : next = seed
      · subst next
        have eq : seed = final := by simpa [close, computed] using result
        simpa [← eq] using computed
      · apply ih (seed := next)
        simpa [close, computed, fixed] using result

end Disposal

/-- Determine which type parameters a procedure can dispose, directly or in
    a callee. Keep this permission separate from moving a generic value. -/
private def demands (p : Checked) (faulty : List String) (known : Requirements)
    (proc : CheckedProc) (code : List (Instr × Nat)) : Result (List String) := do
  let mut sites := #[]
  for (ins, pc) in code do
    let slotType := fun i => proc.decl.slots[i]!.ty
    let mut types := match ins with
      | .step (.drop i) .. => [slotType i]
      | _ => []
    if let some passed := ins.faultArgs faulty then
      types := types ++ ((proc.unwind[pc]!).filter (fun i => !passed.contains i)).map slotType
    if let .step (.call name args _ _) .. := ins then
      let some callee := p.findProc? name | throw s!"unknown procedure '{name}'"
      let required := (known.lookup name).getD []
      types := types ++ (callee.decl.params.zip args).filterMap fun (n,t) =>
        if required.contains n then some t else none
    for t in types do
      sites := sites.push (proc.decl.body[pc]!.location, t)
  let needed ← Disposal.requirements p.records sites.toList
  return proc.decl.params.filter needed.contains

/-- Each pass can only add formal parameters to the finite set of requirements.
    The fixed point checks concrete uses through recursive and generic calls. -/
def checkDisposal (p : Checked) : Result Unit := do
  unless p.records.any (fun r => r.isResource || r.isHostOwned) do return ()
  let faulty ← p.faultingProcs
  let bodies ← p.procs.mapM fun proc => do return (proc, ← proc.reachable)
  let step := fun (known : Requirements) =>
    bodies.mapM fun (proc,code) => do
      return (proc.decl.name, ← demands p faulty known proc code)
  let size := p.procs.foldl (fun n proc => n + proc.decl.params.length) 1
  discard <| Disposal.close step size (p.procs.map fun proc => (proc.decl.name, []))

end Vive.Values
