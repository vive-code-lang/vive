-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Entries
import Vive.Core.Optimize.ZeroConstruction
import Vive.Core.SSA.Build
import Vive.Core.ScalarInputs.WordActual
import Vive.Core.Optimize.Constants
import Vive.Core.Optimize.Loops.Pricing
import Vive.Core.Optimize.CallPlacement
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Parallel.Site

namespace Vive.Core.ContextCalls

abbrev Arguments := List (Nat × UInt64)

structure Choice where
  source : String
  arguments : Arguments
  sites : Nat
  originalWork : Nat
  residualWork : Nat
  deriving Inhabited, Repr

structure Plan where
  graph : Checked
  choices : Std.HashMap String Choice := {}

structure Site where
  caller : CheckedProc
  firstLocal : Nat
  literals : Thunk (Std.HashMap Nat UInt64)
  pc : Nat
  args? : Option (List SSA.Binding)

private structure Group where
  arguments : Arguments
  sites : List Site
  count : Nat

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

private def issued (code : List (Instr × Nat)) : Nat :=
  code.foldl (fun n (ins,_) => n + match ins with
    | .step op yes no => max 1 (Loops.Work.operation op (yes != no && op.canTakeFailure)).units
    | _ => 1) 0

/-- Formal inputs shared by every incoming site of an earlier worker. -/
private abbrev SharedInputs := Std.HashMap String (Std.HashMap Nat UInt64)

@[inline] private def Site.literal? (s : Site) (inputs : Option (Std.HashMap Nat UInt64))
    (actual : SSA.Binding) : Option UInt64 :=
  let i := actual.home
  let materialized? := fun slot => if slot < s.firstLocal then none else s.literals.get[slot]?
  match actual.input? <|> s.caller.graph.valueAt? s.pc i with
  | some (.literal k) => some k
  | some (.input j) => materialized? i <|> inputs.bind (·[j]?)
  | some (.result pc _ true) =>
    match s.caller.code[pc]! with
    | .step (.bin op _ (.lit a) (.lit b)) .. => some (op.eval a b)
    | _ => materialized? i
  | _ => materialized? i

-- The sparse tuple is sorted by formal position. Walk both rows once until
-- an actual needs a fact from the caller to justify its constant value.
private def Site.forwards (s : Site) (tuple : Arguments) : Bool :=
  s.args?.any (walk 0 tuple)
where
  walk : Nat → Arguments → List SSA.Binding → Bool
    | _, [], _ => false
    | base, (i,_) :: rest, args =>
      match args.drop (i - base) with
      | [] => false
      | a :: tail => (s.literal? none a).isNone || walk (i+1) rest tail

private def Group.requireCallers (g : Group) (known : SharedInputs) (needed : Std.HashSet String) :=
  g.sites.foldl (init := needed) fun acc site =>
    let name := site.caller.decl.name
    if known.contains name && !acc.contains name && site.forwards g.arguments then acc.insert name else acc

-- The operands belong to the checked graph. Borrow their list when
-- collecting known inputs so we allocate just the sparse tuple.
set_option compiler.reuse false in
private def Site.formals (s : Site) (positions : List (Option Nat)) (known : SharedInputs) : Arguments := Id.run do
  let some args := s.args? | return []
  return collect (s.literal? known[s.caller.decl.name]?) positions args
where
  @[specialize] collect (literal? : SSA.Binding → Option UInt64) : List (Option Nat) → List SSA.Binding → Arguments
    | some i :: slots,actual :: args =>
      match literal? actual with
      | some v => (i,v) :: collect literal? slots args
      | none => collect literal? slots args
    | none :: slots,_ :: args => collect literal? slots args
    | _,_ => []

/-- Collect candidate sites before determining their literal contexts.
    Later planning may exhaust its work allowance after the first target. -/
structure CallIndex where
  order : Array String := #[]
  sites : Std.HashMap String (List Site) := {}

def CallIndex.build (callers : List CheckedProc) (candidate : String → Bool) : CallIndex := Id.run do
  let mut order := #[]
  let mut sites : Std.HashMap String (List Site) := {}
  for p in callers do
    let arms := if Parallel.hasGate p then Parallel.workerCalls p else {}
    let firstLocal := p.decl.args.length
    let literals := Thunk.mk fun _ => ScalarInputs.literalActuals p
    for h : pc in [:p.graph.sites.size] do
      let .step (.call name types args _) .. := p.graph.sites[pc].instruction | continue
      unless candidate name do continue
      let site := Site.mk p firstLocal literals pc (if !arms.contains pc && types.isEmpty then some args else none)
      let prior := sites.getD name []
      if prior.isEmpty then order := order.push name
      sites := sites.insert name (site :: prior)
  return ⟨order,sites⟩

/-- Resolve each site's eligible inputs once. Each tuple stores only
    slots with known values, in ascending formal order. -/
private def CallIndex.rows (index : CallIndex) (q : CheckedProc) (requireKnown : Bool := false)
    (known : SharedInputs := {}) : List (Site × Arguments) := Id.run do
  let sites := index.sites.getD q.decl.name []
  if sites.isEmpty then return []
  let positions := q.decl.args.mapIdx fun i slot => if slot.live && (slot.ty matches .word) then some i else none
  let mut rows := []
  for site in sites do
    let args := site.formals positions known
    if requireKnown && args.isEmpty then return []
    rows := (site,args) :: rows
  return rows.reverse

private def commonArgs : Arguments → Arguments → Arguments
  | (i,x) :: xs,(j,y) :: ys =>
    if i < j then commonArgs xs ((j,y) :: ys)
    else if i > j then commonArgs ((i,x) :: xs) ys
    else if x == y then (i,x) :: commonArgs xs ys
    else commonArgs xs ys
  | _,_ => []
termination_by xs ys => xs.length + ys.length

private def uniform? (rows : List (Site × Arguments)) : Option (Group × Bool) := do
  let (_,first) :: rest := rows | none
  guard (!first.isEmpty)
  let mut shared := first
  let mut more := false
  for (_,args) in rest do
    if args == shared then continue
    more := true
    shared := commonArgs shared args
    guard (!shared.isEmpty)
  return (⟨shared,rows.map Prod.fst,rows.length⟩,more)

/-- Sites run from the latest call to the earliest. The first encounter
    with a tuple fixes its priority when two residuals have equal gains. -/
private def groups (rows : List (Site × Arguments)) : List Group := Id.run do
  let mut groups : Std.HashMap Arguments Group := {}
  let mut order := #[]
  for (site,args) in rows do
    let old := groups[args]?
    if old.isNone then order := order.push args
    groups := groups.insert args ⟨args,site :: (old.map (·.sites)).getD [],(old.map (·.count)).getD 0 + 1⟩
  return order.toList.filterMap groups.get?

/-- If there are too many tuples to trial, keep the shared inputs and the
    ones that can immediately resolve a branch in the worker. Calls
    supplying only the shared inputs can keep the general worker. -/
private def branchGroups (q : CheckedProc) (rows : List (Site × Arguments)) (shared : Arguments) : List Group := Id.run do
  let mut selectors := Std.HashSet.ofList (shared.map Prod.fst)
  for site in q.graph.sites do
    let .step (.cmp _ a b) yes no := site.instruction | continue
    if yes == no then continue
    match a.value?,b.value? with
    | some (.input i),some (.literal _) | some (.literal _),some (.input i) =>
      selectors := selectors.insert i
    | _,_ => pure ()
  let count := shared.length
  if selectors.size == count then return []
  return groups (rows.filterMap fun (site,args) =>
    let selected := args.filter (selectors.contains ·.1)
    if selected.length == count then none else some (site,selected))

private def localIndex (g : Checked) (root : String) : CallIndex :=
  let byName := g.proceduresByName
  let pinned := g.procs.foldl (fun (names : Std.HashSet String) p =>
    if Parallel.hasGate p then names.insert p.decl.name else names) (Std.HashSet.ofList (g.openEntries root))
  -- A resident edit lends the row directly under the checked worker's
  -- name. A renamed clone would lower the take and restore operations.
  let pinned := g.residentEdits.foldl (fun names edit => names.insert edit.1) pinned
  .build g.procs fun name => !pinned.contains name && byName[name]?.any fun q =>
    !q.decl.isMethod && q.decl.nativeLeaf.isNone && !q.decl.cold

abbrev ZeroInputs := Std.HashMap String (Std.HashSet Nat)

/-- Intersect all incoming calls to closed workers. A forwarded operand
    needs an already established value, so a cycle cannot prove itself. -/
def zeroInputs (g : Checked) (root : String) : ZeroInputs := Id.run do
  let mut zeros : ZeroInputs := {}
  for q in g.procs do
    let built := ZeroConstruction.sites q
    if !built.isEmpty then zeros := zeros.insert q.decl.name built
  if zeros.isEmpty then return {}
  let calls := localIndex g root
  let mut shared : ZeroInputs := {}
  for name in calls.order do
    let mut common : Option (Std.HashSet Nat) := none
    for site in calls.sites.getD name [] do
      let owner := site.caller.decl.name
      let made := zeros.getD owner {}
      let passed := shared.getD owner {}
      let mut agree : Std.HashSet Nat := {}
      for (a,i) in (site.args?.getD []).zipIdx do
        if common.any (!·.contains i) then continue
        let known : Bool := match a.input? with
          | some (.result pc src true) => made.contains pc && match site.caller.code[pc]! with
            | .step (.pack dst _) .. | .step (.object (.fill dst ..)) .. => src == dst
            | _ => false
          | some (.input j) => passed.contains j
          | _ => false
        if known then agree := agree.insert i
      common := some agree
      if agree.isEmpty then break
    if let some set := common then
      if !set.isEmpty then shared := shared.insert name set
  return shared

private def propagate (q : CheckedProc) (inputs : InputPlan) (args : Arguments) :=
  let seed : SSA.Environment := Std.HashMap.ofList (args.map fun (i,n) => (SSA.Value.input i,n))
  Optimizer.WordPropagation.analyze q inputs seed

private def residual? (q : CheckedProc) (inputs : InputPlan) (group : Group) (original : Nat)
    (leafOnly := false) : Option (Variant q) := do
  guard (!group.arguments.isEmpty)
  let facts ← propagate q inputs group.arguments
  let worker := facts.materialize inputs
  let code ← worker.reachable.toOption
  let cost := issued code
  guard (cost < original)
  -- A non-leaf public specialization must save at least its remaining cost.
  if leafOnly || (!q.decl.isPrivate && cost > original - cost) then
    guard (!code.any fun (op,_) => op matches .step (.call ..) ..)
  return ⟨group,worker,cost,facts.materialize_decl inputs,facts.materialize_sites inputs,facts.materialize_graph inputs⟩

/-- The index visits each body once. Grouping by tuple keeps its sites
    adjacent, so one pass suffices without a second index of names. -/
private def Group.callers (g : Group) : Nat := Id.run do
  let mut prior := none
  let mut count := 0
  for s in g.sites do
    let name := s.caller.decl.name
    if prior != some name then
      prior := some name
      count := count + 1
  return count

/-- Each tuple carries the number of distinct caller bodies using it.
    Only consider a private dispatcher when every site supplies literals. -/
def CallIndex.supplied? (index : CallIndex) (q : CheckedProc) : Option (List (Arguments × Nat)) :=
  match groups (index.rows q true) with
  | [] => none
  | contexts => some (contexts.map fun g => (g.arguments,g.callers))

/-- Charge for the dynamic integer operations on all reachable forward
    paths. A conditional charges for its test and both arms. -/
private def scalarWork? (formals : Array Slot) (worker : CheckedProc) (reduced : Bool) (code : List (Instr × Nat)) : Option Nat := do
  let refuses := fun (i : Nat) => worker.code[i]? matches some (.ret false)
  let fresh := fun (d : Nat) => !formals[d]?.any (·.live)
  let mut success := false
  let mut cost := 0
  for (ins,pc) in code do
    match ins with
    | .step (.set d _) yes _ => guard (fresh d && pc < yes)
    | .step (.divmod x y (.lit _) (.lit b)) yes _ => guard (b != 0 && fresh x && fresh y && pc < yes)
    | .step (.scalar d (.integer ..)) yes no =>
      guard (fresh d && pc < yes && pc < no)
      cost := cost + 1
    | .step (.scalar d (.wordOfBool ..)) yes _ | .step (.select _ d ..) yes _
    | .step (.bin _ d _ _) yes _ | .step (.countZeros _ d _) yes _ =>
      guard (fresh d && pc < yes)
      cost := cost + 1
    | .jump dst => guard (pc < dst)
    | .step (.cmp ..) yes no =>
      guard (pc < yes && pc < no && (reduced || refuses yes || refuses no))
      cost := cost + 1
    | .ret ok => success := success || ok
    | _ => failure
  guard success
  return cost

/-- Price the dynamic operations if every supplied context reduces to
    forward scalar work. Otherwise charge the smaller reachable
    bodies whose remaining calls fit the supplied predicate. -/
def residualPrice? (q : CheckedProc) (contexts : List (Arguments × Nat)) (budget : Nat)
    (cheap : String → Bool) : Option Nat := do
  guard (!q.decl.cold && q.decl.nativeLeaf.isNone)
  guard (contexts.length ≤ budget)
  let original := (← q.reachable.toOption).length
  let formals := q.decl.args.toArray
  let simple := q.decl.args.countP (!·.live) == 1 && q.decl.slots.all (·.ty.isScalar)
  let mut scalar := if simple then some 0 else none
  let mut price := 0
  let mut additional := 0
  for (args,callers) in contexts do
    let facts ← propagate q {} args
    let worker := facts.materialize {}
    let code ← worker.reachable.toOption
    let size := code.length
    if let some work := scalar then
      if let some cost := scalarWork? formals worker (size < original) code then
        -- Each further caller body may embed its own copy. Bound that
        -- added work by the original body, as for private clones.
        additional := additional + (callers - 1) * cost
        let charge := work + max 1 cost
        guard (charge ≤ budget)
        scalar := if additional ≤ original then some charge else none
      else scalar := none
    price := if size < original then price + size else budget + 1
    unless scalar.isSome do
      guard (price ≤ budget)
      for (op,_) in code do
        if let .step (.call n ..) .. := op then guard (cheap n)
  return scalar.getD price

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
  let classes := localIndex g root
  let mut known : SharedInputs := {}
  let mut available := []
  let mut needed : Std.HashSet String := {}
  let mut chosen : Std.HashMap String Choice := {}
  let mut replace : Std.HashMap String (Sourced g) := {}
  let mut redirect : Std.HashMap (String × Nat) String := {}
  let mut newWorkers : Array (Sourced g) := #[]
  let mut names := Std.HashSet.ofList (g.procs.map (·.decl.name))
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
        while names.contains target do target := target ++ "_"
        names := names.insert target
        let worker := {v.worker with decl := {v.worker.decl with name := target}}
        newWorkers := newWorkers.push ⟨worker,q,member,by simp [worker,v.original],v.positions,v.source⟩
        for site in v.group.sites do redirect := redirect.insert (site.caller.decl.name,site.pc) target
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
  let all := existing ++ newWorkers.toList
  let signatures := SSA.signatures (all.map (·.val.decl))
  let patched := Std.HashSet.ofList (redirect.toList.map (fun entry => entry.1.1))
  let procs := all.map fun source => Id.run do
    let p := source.val
    unless patched.contains p.decl.name do return p
    let changed := p.code.mapIdx fun i ins => match ins,redirect[(p.decl.name,i)]? with
      | .step (.call _ ty args win) yes no,some target => .step (.call target ty args win) yes no
      | _,_ => ins
    return {p with graph := SSA.build p.decl changed signatures (inputs.getD · [])}
  return ⟨{g with procs},chosen⟩

private def Retains (g : Checked) (p : Plan) := ∀ q ∈ p.graph.procs, Traced g q

private theorem preserve {g : Checked} {test : Prop} [Decidable test] {rest : Plan}
    (kept : Retains g rest) : Retains g (if test then ⟨g,{}⟩ else rest) := by
  split
  · exact fun q h => ⟨q,h,rfl,.refl _,.self⟩
  · exact kept

private theorem patch (s : Sourced g) {test : Prop} [Decidable test] (edits : Optimizer.SourcePC s.val.code code) :
    Traced g (if test then {s.val with graph := SSA.build s.val.decl code calls inputs} else s.val) := by
  split
  · obtain ⟨q,mem,src,prior,_⟩ := s.property
    exact ⟨q,mem,src,(prior.trans edits).trans (.built ..),.built _ _ _ _⟩
  · exact s.property

theorem traced (member : q ∈ (prepare g root inputs).graph.procs) : Traced g q := by
  suffices Retains g (prepare g root inputs) from this _ member
  unfold prepare
  apply preserve
  apply preserve
  intro w hit
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hit
  apply patch s
  apply Optimizer.SourcePC.map
  intro pc ins h
  split at h
  · cases h
  · rfl

theorem indexed (member : q ∈ (prepare g root inputs).graph.procs) : Indexed g q := (traced member).indexed

theorem source (member : q ∈ (prepare g root inputs).graph.procs) : HasSource g q := by
  obtain ⟨p,mem,src,_⟩ := indexed member
  exact ⟨p,mem,src⟩

end Vive.Core.ContextCalls
