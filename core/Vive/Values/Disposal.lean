import Vive.Values.CallEffects

namespace Vive.Values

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

/-- Determine which type parameters a procedure can dispose, directly or in
    a callee. Keep this permission separate from moving a generic value. -/
private def demands (records : List Record) (known : Requirements)
    (proc : CheckedProc) (code : List DemandSite) : Result (List String) := do
  let mut sites := #[]
  for site in code do
    let slotType := fun i => proc.decl.slots[i]!.ty
    let mut types := match site.instruction with
      | .step (.drop i) .. => [slotType i]
      | _ => []
    if let some passed := site.transferred then
      types := types ++ ((proc.unwind[site.pc]!).filter (fun i => !passed.contains i)).map slotType
    if let .step (.call name ..) .. := site.instruction then
      let some bindings := site.calleeBindings | throw s!"unknown procedure '{name}'"
      let required := (known.lookup name).getD []
      types := types ++ bindings.filterMap fun (n,t) =>
        if required.contains n then some t else none
    for t in types do
      sites := sites.push (proc.decl.body[site.pc]!.location, t)
  let needed ← Disposal.requirements records sites.toList
  return proc.decl.params.filter needed.contains

/-- Each pass can only add formal parameters to the finite set of requirements.
    The fixed point checks concrete uses through recursive and generic calls. -/
def checkDisposal (p : Checked) (instances : List ProcInstance := []) : Result Unit := do
  unless p.records.any (fun r => r.isResource || r.isHostOwned) do return ()
  let faulty ← p.callRestrictions instances false
  let bodies ← p.procs.mapM fun proc => do return (proc, ← proc.filterMapReachable (demandSite? p faulty))
  let step := fun (known : Requirements) =>
    bodies.mapM fun (proc,code) => do
      return (proc.decl.name, ← demands p.records known proc code)
  let size := p.procs.foldl (fun n proc => n + proc.decl.params.length) 1
  discard <| Disposal.close step size (p.procs.map fun proc => (proc.decl.name, []))

namespace Disposal.Analysis

/-- Compile-time access to the checked disposal sites and their actual inference step. -/
noncomputable abbrev Site := DemandSite
noncomputable abbrev pc (s : Site) := s.pc
noncomputable abbrev instruction (s : Site) := s.instruction
noncomputable abbrev transferred (s : Site) := s.transferred
noncomputable abbrev select := demandSite?
noncomputable abbrev infer := demands

end Disposal.Analysis

end Vive.Values
