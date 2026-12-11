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

private def issued (q : CheckedProc) (flow : ProcFlow) : Nat := Id.run do
  if flow.allReachable then return Loops.Work.procedure q
  let mut work := 0
  for h : pc in [:flow.live.size] do
    if flow.live[pc] then work := work + Loops.Work.issued q.code[pc]!
  return work

private def residual? (q : CheckedProc) (inputs : InputPlan) (group : Group) (original : Nat)
    (leafOnly := false) : Option (Variant q) := do
  guard (!group.arguments.isEmpty)
  let facts ← Optimizer.WordPropagation.analyze q inputs group.arguments.seed
  let worker := facts.materialize inputs
  let flow ← worker.bodyFlow.toOption
  let cost := issued worker flow
  guard (cost < original)
  -- A non-leaf public specialization must save at least its remaining cost.
  if leafOnly || (!q.decl.isPrivate && cost > original - cost) then
    guard flow.calls.isEmpty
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

private structure Proposal (q : CheckedProc) where
  uniform? : Option Group
  original : Nat
  remaining : Nat
  inPlace : Bool := false
  ranked : Array (Variant q) := #[]

/-- A worker can supply common inputs to its callees even if no trial
    reduces its own cost. Keep this evidence with the remaining allowance. -/
private def propose (q : CheckedProc) (inputs : InputPlan) (rows : List (Site × Arguments))
    (work : Nat) : Option (Proposal q) := do
  guard (rows.any (!·.2.isEmpty))
  let mixed := !q.decl.isPrivate && rows.any (·.2.isEmpty)
  if mixed then guard (q.code.any (· matches .step (.call ..) ..))
  let uniform := if mixed then none else uniform? rows
  let common := if q.decl.isPrivate then none else uniform
  let mut entries := match common, uniform with
    | some _, _ => []
    | none, some (group,false) => [group]
    | none, _ => if mixed then branchGroups q rows [] else groups rows
  guard (common.isSome || entries.any (!·.arguments.isEmpty))
  let original := q.bodyFlow.toOption.elim 0 (issued q)
  let proposal : Proposal q := {uniform? := uniform.map Prod.fst, original, remaining := work}
  let mut keepGeneral := mixed
  if let some (group,more) := common then
    if let some v := residual? q inputs group original then
      return {proposal with ranked := #[v], inPlace := true, remaining := work - q.code.size}
    -- At most one extra trial before the bounded split. Calls supplying
    -- exactly the unsuccessful shared inputs keep the general worker.
    unless more && 2 * q.code.size ≤ work do return proposal
    entries := groups rows
    keepGeneral := entries.any (·.arguments == group.arguments)
    if keepGeneral then entries := entries.filter (·.arguments != group.arguments)
  let mut (variants,remaining) := refine q inputs entries original work keepGeneral mixed
  -- If the cross product of selectors and unrelated inputs fails to
  -- specialize, try the selectors alone within the same allowance.
  if variants.isEmpty && !mixed && !q.decl.isPrivate && q.code.size ≤ remaining then
    let shared := (common.map (·.1.arguments)).getD []
    let branches := branchGroups q rows shared
    if branches.map Group.arguments != entries.map Group.arguments then
      keepGeneral := true
      (variants,remaining) := refine q inputs branches original remaining keepGeneral mixed
  let ranked := variants.qsort fun a b =>
    let gain := fun (v : Variant q) => v.group.count*(original-v.residual)
    gain a * b.residual > gain b * a.residual
  return {proposal with ranked, remaining, inPlace := !keepGeneral && entries.length ≤ 1}

private structure Selection (g : Checked) where
  workers : List CheckedProc
  choices : Std.HashMap String Choice
  traced : ∀ q ∈ workers, Traced g q

private def Selection.unchanged (g : Checked) : Selection g :=
  ⟨g.procs,{},fun q h => ⟨q,h,rfl,.refl _,.self⟩⟩

private def select (g : Checked) (root : String) (inputs : InputPlan) : Selection g := Id.run do
  if g.procs.length < 2 then return .unchanged g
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
    let some proposal := propose q inputs (classes.rows q false known) work | continue
    work := proposal.remaining
    let original := proposal.original
    if let some group := proposal.uniform? then
      known := known.insert name (.ofList group.arguments)
      available := (name,group,original) :: available
    let mut budget := original
    for v in proposal.ranked do
      let count := v.group.count
      -- An additional specialized body consumes its full residual.
      let charge := if proposal.inPlace then 0 else v.residual
      if charge > budget then continue
      let mut target := name
      if !proposal.inPlace then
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
  if chosen.isEmpty then return .unchanged g
  -- A group can draw on earlier contexts only. Walking backward adds
  -- exactly the retained workers used as witnesses by chosen calls.
  for (name,group,original) in available do
    if needed.contains name && !chosen.contains name then
      chosen := chosen.insert name ⟨name,group.arguments,group.count,original,original⟩
      needed := group.requireCallers known needed
  let existing := g.procs.attach.map fun ⟨p,member⟩ => replace.getD p.decl.name ⟨p,p,member,rfl,.refl _,.self⟩
  let procs := (link existing newWorkers redirects inputs).unattach
  return ⟨procs,chosen,by
    intro q hit
    obtain ⟨source,_⟩ := List.mem_unattach.mp hit
    exact source⟩

/-- Specialize workers at their incoming literal arguments. A private
    worker's clones share one allowance for additional instructions.
    Public variants together must fit one original body. With a dynamic
    site, only specialize selectors forwarding a single checked call. -/
def prepare (g : Checked) (root : String) (inputs : InputPlan) : Plan :=
  let selection := select g root inputs
  ⟨{g with procs := selection.workers},selection.choices⟩

theorem records (g : Checked) (root : String) (inputs : InputPlan) :
    (prepare g root inputs).graph.records = g.records := rfl

theorem traced (member : q ∈ (prepare g root inputs).graph.procs) : Traced g q :=
  (select g root inputs).traced q member

theorem indexed (member : q ∈ (prepare g root inputs).graph.procs) : Indexed g q := (traced member).indexed

theorem source (member : q ∈ (prepare g root inputs).graph.procs) : HasSource g q := by
  obtain ⟨p,mem,src,_⟩ := indexed member
  exact ⟨p,mem,src⟩

end Vive.Core.ContextCalls
