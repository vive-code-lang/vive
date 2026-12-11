-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.BodyFlow
import Vive.Core.Optimize.CallPlacement
import Vive.Core.Optimize.Constants
import Vive.Core.Optimize.ContextCalls.Groups
import Vive.Core.Optimize.Loops.Work

namespace Vive.Core.ContextCalls

private structure Variant (input : CheckedProc) where
  group : Group
  worker : CheckedProc
  residual : Nat
  original : worker.decl = input.decl
  positions : Optimizer.SourcePC input.code worker.code
  source : worker.graph.From input.graph

/-- Private clone names can differ. The rest of the declaration, including
    the lexical name and every source row, comes from one input worker. -/
def HasSource (g : Checked) (q : CheckedProc) :=
  ∃ p ∈ g.procs, q.decl = {p.decl with name := q.decl.name}

def Indexed (g : Checked) (q : CheckedProc) :=
  ∃ p ∈ g.procs, q.decl = {p.decl with name := q.decl.name} ∧ Optimizer.SourcePC p.code q.code

def Traced (g : Checked) (q : CheckedProc) :=
  ∃ p ∈ g.procs, q.decl = {p.decl with name := q.decl.name} ∧ Optimizer.SourcePC p.code q.code ∧ q.graph.From p.graph

theorem Traced.indexed (given : Traced g q) : Indexed g q := by
  obtain ⟨p,mem,decl,pcs,_⟩ := given
  exact ⟨p,mem,decl,pcs⟩

private abbrev Sourced (g : Checked) := {q : CheckedProc // Traced g q}

/-- A previous specialization of the caller may have removed the call.
    Preserve every other instruction and both of the call's continuations. -/
private def redirect (code : Array Instr) (target : Nat × String) : Array Instr :=
  let (pc,name) := target
  match code[pc]! with
  | .step (.call _ ty args win) yes no => code.set! pc (.step (.call name ty args win) yes no)
  | _ => code

private theorem redirect_sites (targets : List (Nat × String)) (code : Array Instr) :
    Optimizer.SourcePC code (targets.foldl redirect code) := by
  induction targets generalizing code with
  | nil => exact .refl _
  | cons t rest ih =>
    apply Optimizer.SourcePC.trans _ (ih (redirect code t))
    obtain ⟨pc,name⟩ := t
    simp only [redirect]
    split <;> first | exact .step | exact .refl _

private def Sourced.patch (s : Sourced g) (targets : List (Nat × String))
    (calls : SSA.Signatures) (inputs : InputPlan) : Sourced g :=
  let p := s.val
  let code := targets.foldl redirect p.code
  ⟨{p with graph := SSA.build p.decl code calls (inputs.getD · [])}, by
    obtain ⟨q,mem,src,prior,_⟩ := s.property
    exact ⟨q,mem,src,(prior.trans (redirect_sites targets p.code)).trans (.built ..),.built ..⟩⟩

/-- An in-place specialization keeps its name. Only clones change call
    targets and need a new signature index, shared by every edited caller. -/
private def link (existing : List (Sourced g)) (clones : Array (Sourced g))
    (redirects : Std.HashMap String (List (Nat × String))) (inputs : InputPlan) : List (Sourced g) :=
  if clones.isEmpty then existing else
    let all := existing ++ clones.toList
    let calls := SSA.signatures (all.map (·.val.decl))
    all.map fun s => redirects[s.val.decl.name]?.elim s fun sites => s.patch sites calls inputs

private def issued (code : List (Instr × Nat)) : Nat :=
  code.foldl (fun n (ins,_) => n + Loops.Work.issued ins) 0

private def residual? (q : CheckedProc) (inputs : InputPlan) (group : Group) (original : Nat)
    (leafOnly := false) : Option (Variant q) := do
  guard (!group.arguments.isEmpty)
  let facts ← Optimizer.WordPropagation.analyze q inputs group.arguments.seed
  let worker := facts.materialize inputs
  let code ← worker.reachable.toOption
  let cost := issued code
  guard (cost < original)
  -- A non-leaf public specialization must save at least its remaining cost.
  if leafOnly || (!q.decl.isPrivate && cost > original - cost) then
    guard (!code.any fun (op,_) => op matches .step (.call ..) ..)
  return ⟨group,worker,cost,facts.materialize_decl inputs,facts.materialize_sites inputs,facts.materialize_graph inputs⟩

/-- A public split must price its full set of residuals. The remaining
    work also accounts for trials that yielded no useful reduction. -/
private def refine (q : CheckedProc) (inputs : InputPlan) (entries : List Group)
    (original available : Nat) (keepGeneral mixed : Bool) : Array (Variant q) × Nat := Id.run do
  let mut work := available
  let mut variants := #[]
  let contexts := entries.length
  let shared := !keepGeneral && contexts ≤ 1
  if !q.decl.isPrivate && !shared && contexts * q.code.size > work then return (#[],work)
  let split := !q.decl.isPrivate && !shared && !mixed
  let mut total := 0
  for group in entries do
    if group.arguments.isEmpty then continue
    if q.code.size > work then break
    work := work - q.code.size
    if let some v := residual? q inputs group original (keepGeneral && !mixed) then
      if mixed && (CallPlacement.directForwardTarget? v.worker).isNone then continue
      total := total + v.residual
      if split && total > original then break
      variants := variants.push v
    else if split then break
  if split && variants.size != contexts then return (#[],work)
  return (variants,work)

/-- Price a local calling context by constant-propagating its actual SSA
    inputs and counting the reachable operations in the residual worker.
    Equal argument tuples share a body. With one context the original worker
    can specialize in place. Several private contexts share one callee-wide allowance
    for additional instructions. Public variants together fit one original body.
    If every site supplies literals, all refinements must succeed. With a
    dynamic site, only expose fixed selectors that forward one checked call. -/
def prepare (g : Checked) (root : String) (inputs : InputPlan) : Plan := Id.run do
  if g.procs.length < 2 then return ⟨g,{}⟩
  let names := g.proceduresByName
  let classes := CallIndex.forRoot g root names
  let mut known : SharedInputs := {}
  let mut available := []
  let mut needed : Std.HashSet String := {}
  let mut chosen : Std.HashMap String Choice := {}
  let mut replace : Std.HashMap String (Sourced g) := {}
  let mut redirects : Std.HashMap String (List (Nat × String)) := {}
  let mut newWorkers : Array (Sourced g) := #[]
  let mut work := g.procs.foldl (fun n p => n+p.code.size) 0
  for member : q in g.procs do
    let name := q.decl.name
    if q.code.size > work then continue
    let rows := classes.rows q false known
    if rows.all (·.2.isEmpty) then continue
    let mixed := !q.decl.isPrivate && rows.any (·.2.isEmpty)
    if mixed && !(q.code.any (· matches .step (.call ..) ..)) then continue
    let uniform := if mixed then none else uniform? rows
    let common := if q.decl.isPrivate then none else uniform
    let mut entries := match common, uniform with
      | some _, _ => []
      | none, some (group, false) => [group]
      | none, _ => if mixed then branchGroups q rows [] else groups rows
    unless common.isSome || entries.any (!·.arguments.isEmpty) do continue
    let original := issued (q.reachable.toOption.getD [])
    -- Forward inputs agreed on by every caller. If this worker stays
    -- intact, its context lets the reader justify a later specialization.
    if let some (group, _) := uniform then
      known := known.insert name (.ofList group.arguments)
      available := (name,group,original) :: available
    let mut variants := #[]
    let mut keepGeneral := mixed
    if let some (group,more) := common then
      if let some v := residual? q inputs group original then
        variants := #[v]
        work := work - q.code.size
      else
        -- At most one extra trial per worker before the bounded split.
        unless more && 2 * q.code.size ≤ work do continue
        entries := groups rows
        -- Calls supplying exactly the unsuccessful shared inputs keep the
        -- original worker. Only the more specific tuples need a trial.
        keepGeneral := entries.any (·.arguments == group.arguments)
        if keepGeneral then entries := entries.filter (·.arguments != group.arguments)
    if !entries.isEmpty then
      (variants,work) := refine q inputs entries original work keepGeneral mixed
      -- A family can have both selector and unrelated literal inputs.
      -- If their cross product fails to specialize, try the selectors
      -- alone within the same budget, retaining the general worker.
      if variants.isEmpty && !mixed && !q.decl.isPrivate && q.code.size ≤ work then
        let shared := (common.map (·.1.arguments)).getD []
        let branches := branchGroups q rows shared
        if branches.map Group.arguments != entries.map Group.arguments then
          keepGeneral := true
          (variants,work) := refine q inputs branches original work keepGeneral mixed
    let shared := !keepGeneral && entries.length ≤ 1
    let ranked := variants.qsort fun a b =>
      let gain := fun (v : Variant q) => v.group.count*(original-v.residual)
      gain a * b.residual > gain b * a.residual
    let mut budget := original
    for v in ranked do
      let count := v.group.count
      -- An additional specialized body consumes its full residual.
      let charge := if shared then 0 else v.residual
      if charge > budget then continue
      let mut target := name
      if !shared then
        target := name ++ "_context_" ++ toString newWorkers.size
        while names.contains target || chosen.contains target do target := target ++ "_"
        let worker := {v.worker with decl := {v.worker.decl with name := target}}
        newWorkers := newWorkers.push ⟨worker,q,member,by simp [worker,v.original],v.positions,v.source⟩
        for site in v.group.sites do
          redirects := redirects.alter site.caller.decl.name fun prior => some ((site.pc,target) :: prior.getD [])
      else
        replace := replace.insert name ⟨v.worker,q,member,by rw [v.original],v.positions,v.source⟩
      needed := v.group.requireCallers known needed
      chosen := chosen.insert target ⟨name,v.group.arguments,count,original,v.residual⟩
      budget := budget-charge
  if chosen.isEmpty then return ⟨g,{}⟩
  -- A group can draw on earlier contexts only. Walking backward adds
  -- exactly the retained workers used as witnesses by chosen calls.
  for (name,group,original) in available do
    if needed.contains name && !chosen.contains name then
      chosen := chosen.insert name ⟨name,group.arguments,group.count,original,original⟩
      needed := group.requireCallers known needed
  let existing := g.procs.attach.map fun ⟨p,member⟩ => replace.getD p.decl.name ⟨p,p,member,rfl,.refl _,.self⟩
  let procs := (link existing newWorkers redirects inputs).unattach
  return ⟨{g with procs},chosen⟩

private def Retains (g : Checked) (p : Plan) := ∀ q ∈ p.graph.procs, Traced g q

private theorem preserve {g : Checked} {test : Prop} [Decidable test] {rest : Plan}
    (kept : Retains g rest) : Retains g (if test then ⟨g,{}⟩ else rest) := by
  split
  · exact fun q h => ⟨q,h,rfl,.refl _,.self⟩
  · exact kept

theorem traced (member : q ∈ (prepare g root inputs).graph.procs) : Traced g q := by
  suffices Retains g (prepare g root inputs) from this _ member
  unfold prepare
  apply preserve
  apply preserve
  intro w hit
  obtain ⟨source,_⟩ := List.mem_unattach.mp hit
  exact source

theorem indexed (member : q ∈ (prepare g root inputs).graph.procs) : Indexed g q := (traced member).indexed

theorem source (member : q ∈ (prepare g root inputs).graph.procs) : HasSource g q := by
  obtain ⟨p,mem,src,_⟩ := indexed member
  exact ⟨p,mem,src⟩

end Vive.Core.ContextCalls
