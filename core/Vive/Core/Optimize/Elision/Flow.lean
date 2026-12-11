-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Certificate
import Vive.Core.Optimize.Elision.Trials

/-! Search backwards for bounds at indexed accesses and loop entries.
    Only the certificate checker can authorize an omission. -/
namespace Vive.Core.Optimizer.Elision

private structure Search where
  scope : Scope
  hints : Hints
  incoming : Array (List (Nat × Thunk Edge))
  headers : Std.HashSet Nat
  /-- First target of a backward edge, or the end of the procedure. -/
  firstHeader : Nat
  trials : Option Trials

private def search (p : CheckedProc) (inputs : Frames) (scope : Scope) (hints : Hints) : Search := Id.run do
  let mut incoming := Array.replicate p.code.size []
  let mut headers : Std.HashSet Nat := {}
  let len := p.decl.slots.length
  for h : pc in [:p.code.size] do
    unless scope.member pc do continue
    for (dst,e) in searchEdges len inputs p.code[pc] do
      if scope.member dst then
        incoming := incoming.modify dst ((pc,e) :: ·)
        if dst ≤ pc then headers := headers.insert dst
  -- At a join, try a shortest path from the scope entry before exploring
  -- longer paths and loop backedges. Keep all predecessor obligations.
  let mut queue := #[scope.start]
  let mut visited := (Array.replicate p.code.size false).set! scope.start true
  for i in [:p.code.size] do
    if i == queue.size then break
    let pc := queue[i]!
    for dst in p.code[pc]!.successors do
      unless scope.member dst && !visited[dst]! do continue
      visited := visited.set! dst true
      queue := queue.push dst
      -- All edges from one instruction are adjacent in the incoming list.
      let before := incoming[dst]!
      if before.head?.any (·.1 == pc) then continue
      let (first,rest) := before.partition (·.1 == pc)
      incoming := incoming.set! dst (first ++ rest)
  let trials := if scope.entry.isEmpty && hints.isEmpty then some (Trials.prepare p queue) else none
  return ⟨scope,hints,incoming,headers,headers.fold min p.code.size,trials⟩

private structure Query (α : Type) where
  pc : Nat
  demand : α
  deriving Ord

/-- Failed searches share an antichain by program counter and linear
    part. If we could not establish an inequality, trying a stronger
    offset on the same path cannot justify the weaker one. Keep only
    the weakest missed offset. Positive evidence always takes priority. -/
private abbrev Misses :=
  -- Specialize the usual pair order without allocating two projections per comparison.
  letI : Ord (Variable × Int) := ⟨fun a b => (compare a.1 b.1).then (compare a.2 b.2)⟩
  Std.TreeMap (Query Terms) Int

/-- Retain the strongest established offset for a shared linear part.
    A later, weaker demand can reuse it without walking the path again. -/
private def Row.offer (row : Row) (g : Form) :=
  g :: row.filter fun f => f.terms != g.terms

/-- Reduction changes the first prerequisite by the same constant as the
    original demand. A nonnegative literal or a stronger predecessor row
    can therefore suggest a tighter bound. -/
private def surplus (rows : Rows) (pc : Nat) : Row → Int
  | [] => 0
  | need :: _ =>
    if need.terms.isEmpty then need.offset else
    match (rows.getD pc []).find? (·.terms == need.terms) with
    | some fact => need.offset - fact.offset
    | none => 0

/-- A tighter offset can change which multipliers apply. Check the
    proposal against each incoming edge before replacing the row. -/
private def carry (c : Search) (rows : Rows) (pc : Nat) (goal : Form) (extra : Int) : Rows := Id.run do
  if extra ≤ 0 then return rows
  let g := {goal with offset := goal.offset - extra}
  let local_ := rows.getD pc []
  if local_.entails g then return rows
  unless c.incoming[pc]!.all (fun (src,e) => decide (e.get.Justifies (rows.getD src []) (c.hints.getD src []) g)) do
    return rows
  return rows.insert pc (local_.offer g)

private inductive Demand where
  | word | extent | bound
  deriving Ord

private structure Attempt where
  seen : Misses := {}
  saved : Std.TreeMap (Query Demand) Form := {}
  /-- All rows and transient misses added by this attempt are at or above this PC. -/
  first : Nat := 0

/-- Retain one index, extent and index/extent relation per site. A miss
    can be shared only when no earlier site has provisional facts from
    this attempt. -/
private def Attempt.key? (m : Attempt) (pc : Nat) (g : Form) : Option (Query Demand) := do
  guard (0 < pc && pc ≤ m.first)
  match g.terms with
  | [(.word _,_)] => some ⟨pc,.word⟩
  | [(.size _,_)] => some ⟨pc,.extent⟩
  | [(.word _,_),(.size _,_)] => some ⟨pc,.bound⟩
  | _ => none

private abbrev ActiveHeaders := List (Nat × List Variable)

/-- Keep the tightest margin across successful edges and the largest PC
    visited across all alternatives, including failures. -/
private structure Progress where
  rows? : Option Rows
  room : Option Int
  latest : Nat
  deriving Inhabited

/-- Return the largest PC visited, including failed alternatives. A miss
    can be reused only if the entire predecessor search stayed below its
    starting PC, where earlier provisional rows cannot affect it. -/
private partial def derive (c : Search) (active : ActiveHeaders) (rows : Rows)
    (pc : Nat) (goal : Form) : StateM Attempt (Option Rows × Nat) := do
  let known := rows.getD pc []
  if known.entails goal then return (some rows,pc)
  if pc == c.scope.start && !c.scope.entry.entails goal then return (none,pc)
  if c.scope.excludes c.hints goal || c.trials.any (·.refutes pc goal) then return (none,pc)
  let key := Query.mk pc goal.terms
  if ((← get).seen[key]?).any (goal.offset ≤ ·) then return (none,pc)
  let mut active := active
  let mayCycle := c.firstHeader ≤ pc
  if mayCycle && c.headers.contains pc then
    let header := (pc,goal.terms.map Prod.fst)
    if active.contains header then return (none,pc)
    active := header :: active
  let save? := (← get).key? pc goal
  if pc < (← get).first then modify fun m => {m with first := pc}
  if let some k := save? then
    if ((← get).saved[k]?).any (fun missed => goal.offset ≤ missed.offset && goal.terms == missed.terms) then
      modify fun m => {m with seen := m.seen.insert key goal.offset}
      return (none,pc)
  let extra : Option Int := if pc == c.scope.start || goal.terms.isEmpty then some 0 else none
  -- Only cycles can use the target row while checking predecessors.
  let found := if mayCycle then rows.insert pc (known.offer goal) else rows
  let ⟨result,room,latest⟩ ← predecessors active found c.incoming[pc]! extra 0
  let some found := result | do
    modify fun m => {m with
      seen := m.seen.insert key goal.offset
      saved := match save? with
        | some k => if latest < pc then m.saved.insert k goal else m.saved
        | none => m.saved}
    return (none,max pc latest)
  let found := if mayCycle then found else found.insert pc (known.offer goal)
  return (some (carry c found pc goal (room.getD 0)),max pc latest)
where
  predecessors (path : ActiveHeaders) (found : Rows)
      (incoming : List (Nat × Thunk Edge)) (extra : Option Int) (latest : Nat) :
      StateM Attempt Progress := do
    let (src,e) :: rest := incoming | return ⟨some found,extra,latest⟩
    let options := e.get.alternatives goal (c.hints.getD src [])
    let ⟨trial,room,reached⟩ ← choose path found src options extra latest
    let some next := trial | return ⟨none,room,reached⟩
    predecessors path next rest room reached

  choose (path : ActiveHeaders) (found : Rows) (site : Nat)
      (options : List Row) (extra : Option Int) (latest : Nat) :
      StateM Attempt Progress := do
    let needs :: rest := options | return ⟨none,extra,latest⟩
    let (trial,reached) ← prerequisites path found site needs latest
    let some more := trial | choose path found site rest extra reached
    if extra == some 0 then return ⟨trial,extra,reached⟩
    let room := surplus more site needs
    return ⟨trial,some (min room (extra.getD room)),reached⟩

  prerequisites (path : ActiveHeaders) (found : Rows) (site : Nat)
      (needs : Row) (latest : Nat) : StateM Attempt (Option Rows × Nat) := do
    let g :: rest := needs | return (some found,latest)
    let (checked,reached) ← derive c path found site g
    let latest := max latest reached
    let some next := checked | return (none,latest)
    prerequisites path next site rest latest

def establish (p : CheckedProc) (inputs : Frames) (scope : Scope) (hints : Hints)
    (pcs : Array Nat) (goal : Instr → Option Form := fun i => (Access.atInstr i).map Form.fits) :
    Option (Certificate p inputs scope) := do
  guard (!pcs.isEmpty)
  let c := search p inputs scope hints
  let mut rows : Rows := {}
  -- Share failed roots and bounded misses at closed prefixes. Other
  -- intermediate forms can pair every current index with every earlier one.
  let share := pcs.size > 1
  let mut saved := {}
  let mut roots : Misses := {}
  for pc in pcs do
    if let some g := p.code[pc]?.bind goal then
      let first := if share then pc else 0
      let ((out,_),m) := (derive c [] rows pc g).run {seen := roots,saved,first}
      saved := m.saved
      -- A failure adds only this root. A success may change earlier
      -- rows and forget earlier root misses. Keep only unchanged prefixes.
      if let some (last,_) := saved.maxEntry? then
        let changed := if out.isNone then pc else
          min m.first ((roots.minEntry?.map (·.1.pc)).getD m.first)
        if changed < last.pc then saved := {}
      match out with
      | some more =>
        rows := more
        -- Only a cycle can use a provisional fact from its own path.
        -- On forward edges an earlier failure is independent of that path.
        if !c.headers.isEmpty then roots := {}
      | none => roots := roots.insert ⟨pc,g.terms⟩ g.offset
  verify p inputs scope hints rows

def selectSites (p : CheckedProc) (frames : Frames) (scope : Scope) (hints : Hints)
    (claims : Array Nat) (observe := false) : Sites p frames scope :=
  match establish p frames scope hints claims with
  | none => {}
  | some c =>
    let pcs := claims.toList.filter fun pc => (p.code[pc]?.bind Access.atInstr).any (c.admits pc)
    ⟨.ofList pcs,if observe then c.rows else {},fun pc a hit atPC => by
      have member : pc ∈ pcs := by simpa using hit
      exact ⟨c,by simpa [atPC] using (List.mem_filter.mp member).2⟩⟩

private def entryRows (p : CheckedProc) (head : Nat) (inside : Std.HashSet Nat) (facts : Row) : Option Rows := do
  let c := search p .opaque {} {}
  let mut rows : Rows := {}
  for (src,e) in c.incoming[head]! do
    if inside.contains src then continue
    for g in facts do
      rows ← (e.get.alternatives g []).findSome? fun needs =>
        needs.foldlM (fun found h => ((derive c [] found src h).run' {}).1) rows
  return rows

def verifyEntry (p : CheckedProc) (head : Nat) (inside : Std.HashSet Nat) (facts : Row) :
    Option (PLift (AtEntry p head inside facts)) := do
  if all : facts.all Form.obvious then return ⟨.inl all⟩
  let rows ← entryRows p head inside facts
  let c ← verify p .opaque {} {} rows
  if h : External p head inside facts c.rows then some ⟨.inr ⟨c,h⟩⟩ else none

/-- Every individual margin can use the same checked table of entry facts. -/
theorem AtEntry.member (h : AtEntry p head inside facts) (mem : g ∈ facts) :
    AtEntry p head inside [g] := by
  have obvious (all : facts.all Form.obvious) : [g].all Form.obvious := by
    simpa using List.all_eq_true.mp all g mem
  rcases h with all | ⟨c,start,checked⟩
  · exact .inl (obvious all)
  · refine .inr ⟨c,fun here => obvious (start here),?_⟩
    intro pc ins atPC outside edge hit toHead fact one
    cases List.mem_singleton.mp one
    exact checked atPC outside edge hit toHead g mem

end Vive.Core.Optimizer.Elision
