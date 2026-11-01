import Vive.Values.CallEffects

namespace Vive.Values

abbrev Disposal.Requirements := List (String × List String)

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

private structure DemandSite where
  pc : Nat
  instruction : Instr
  transferred : Option (List Nat)
  calleeBindings : Option (List (String × Ty)) := none

private def demandSite? (p : Checked) (faulty : CallRestrictions) (ins : Instr) (pc : Nat) :
    Option DemandSite :=
  let transferred := ins.faultArgsWith faulty.contains
  match ins with
  | .step (.call name args ..) .. =>
    let bindings := (p.findProc? name).map fun q => q.decl.params.zip args
    some ⟨pc, ins, transferred, bindings⟩
  | _ =>
    if transferred.isSome || (ins matches .step (.drop _) ..) then
      some {pc, instruction := ins, transferred}
    else none

namespace Disposal.Analysis

noncomputable abbrev Site := DemandSite
@[inline] abbrev pc (s : Site) := s.pc
@[inline] abbrev instruction (s : Site) := s.instruction
@[inline] abbrev transferred (s : Site) := s.transferred
@[inline] abbrev bindings (s : Site) := s.calleeBindings
noncomputable abbrev select := demandSite?

/-- A direct drop and the caller slots retained at a fault site. -/
def localTypes (proc : CheckedProc) (site : Site) : List Ty :=
  let slotType := fun i => proc.decl.slots[i]!.ty
  let direct := match instruction site with
    | .step (.drop i) .. => [slotType i]
    | _ => []
  match transferred site with
  | some passed => direct ++ ((proc.unwind[pc site]!).filter (fun i => !passed.contains i)).map slotType
  | none => direct

/-- A call adds the actual types bound to its callee's disposal requirements. -/
def requiredTypes (known : Requirements) (proc : CheckedProc) (site : Site) : Result (List Ty) := do
  let here := localTypes proc site
  match instruction site with
  | .step (.call name _ _ _) .. =>
    let some bindings := bindings site | throw s!"unknown procedure '{name}'"
    let required := (known.lookup name).getD []
    return here ++ bindings.filterMap fun (n,t) =>
      if required.contains n then some t else none
  | _ => return here

end Disposal.Analysis

/-- Determine which type parameters a procedure can dispose, directly or in
    a callee. Keep this permission separate from moving a generic value. -/
private def demands (records : List Record) (known : Disposal.Requirements)
    (proc : CheckedProc) (code : List DemandSite) : Result (List String) := do
  let mut sites := #[]
  for site in code do
    for t in ← Disposal.Analysis.requiredTypes known proc site do
      sites := sites.push (proc.decl.body[site.pc]!.location, t)
  let needed ← Disposal.requirements records sites.toList
  return proc.decl.params.filter needed.contains

/-- Infer the requirements checked at recursive and generic calls. -/
def Disposal.Analysis.summaries (p : Checked) (faulty : CallRestrictions) : Result Disposal.Requirements := do
  let bodies ← p.procs.mapM fun proc => do return (proc, ← proc.filterMapReachable (demandSite? p faulty))
  let step := fun (known : Disposal.Requirements) =>
    bodies.mapM fun (proc,code) => do
      return (proc.decl.name, ← demands p.records known proc code)
  let size := p.procs.foldl (fun n proc => n + proc.decl.params.length) 1
  Disposal.close step size (p.procs.map fun proc => (proc.decl.name, []))

def checkDisposal (p : Checked) (instances : List ProcInstance := []) : Result Unit := do
  unless p.records.any (fun r => r.isResource || r.isHostOwned) do return ()
  let faulty ← p.callRestrictions instances false
  discard <| Disposal.Analysis.summaries p faulty

namespace Disposal.Analysis

noncomputable abbrev infer := demands

end Disposal.Analysis

end Vive.Values
