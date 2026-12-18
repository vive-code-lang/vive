-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Alternatives
import Vive.Core.Optimize.Elision.Trials

/-! Search backwards for bounds at indexed accesses and loop entries.
    Only the certificate checker can authorize an omission. -/
namespace Vive.Core.Optimizer.Elision

private structure Search where
  code : Array Instr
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
  for i in [:scope.region.elim p.code.size (·.ordered.size)] do
    let pc := scope.region.elim i (·.ordered[i]!)
    for (dst,e) in searchEdges len inputs p.code[pc]! do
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
  return ⟨p.code,scope,hints,incoming,headers,headers.fold min p.code.size,trials⟩

/-- Failed searches share an antichain by program counter and linear
    part. If we could not establish an inequality, trying a stronger
    offset on the same path cannot justify the weaker one. Keep only
    the weakest missed offset. Positive evidence always takes priority. -/
private abbrev Misses :=
  -- Specialize the usual pair order without allocating two projections per comparison.
  letI : Ord (Variable × Int) := ⟨fun a b => (compare a.1 b.1).then (compare a.2 b.2)⟩
  Std.HashMap Nat (Std.TreeMap Terms Int)

/-- Retain the strongest established offset for a shared linear part.
    A later, weaker demand can reuse it without walking the path again. -/
private def Row.offer (row : Row) (g : Form) :=
  g :: row.filter fun f => f.terms != g.terms

/-- Reduction changes the first prerequisite by the same constant as the
    original demand. A nonnegative literal or a stronger predecessor row
    can therefore suggest a tighter bound. -/
private def surplus (row : Row) (need : Form) : Int :=
  if need.terms.isEmpty then need.offset else
  match row.find? (·.terms == need.terms) with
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

private structure Attempt where
  -- One immutable root per site. Keep transient substitutions in their own index.
  roots : Std.TreeMap Nat Form := {}
  seen : Misses := {}
  saved : Std.TreeMap Nat Form := {}
  /-- All rows and transient misses added by this attempt are at or above this PC. -/
  first : Nat := 0
  deriving Nonempty

/-- Retain one index, extent and index/extent relation per site. A miss
    can be shared only when no earlier site has provisional facts from
    this attempt. The three keys for a site start at 3*pc. -/
private def Attempt.key? (m : Attempt) (pc : Nat) (g : Form) : Option Nat := do
  guard (0 < pc && pc ≤ m.first)
  match g.terms with
  | [(.word _,_)] => some (pc*3)
  | [(.size _,_)] => some (pc*3+1)
  | [(.word _,_),(.size _,_)] => some (pc*3+2)
  | _ => none

private abbrev ActiveHeaders := List (Nat × List Variable)

/-- Keep the tightest margin across successful edges and the largest PC
    visited across all alternatives, including failures. -/
private structure Progress where
  rows? : Option Rows
  latest : Nat
  attempt : Attempt
  room : Option Int
  deriving Nonempty

/-- An edge needs all the prerequisites of one reduction. Suspend
    the current search at each prerequisite and resume it with the
    attempted rows and misses. No host call spans two sites. -/
private inductive Request where
  | done (result : Progress)
  | need (path : ActiveHeaders) (rows : Rows) (pc : Nat) (goal : Form)
      (attempt : Attempt) (resume : Progress → Request)

private def Attempt.reject (m : Attempt) (latest : Nat) : Request :=
  .done ⟨none,latest,m,none⟩

private def prerequisites (path : ActiveHeaders) (site : Nat) (resume : Progress → Request) :
    Progress → Row → Request
  | ⟨some rows,latest,m,room⟩, g :: rest => .need path rows site g m fun step =>
      prerequisites path site resume {step with latest := max latest step.latest, room} rest
  | step, _ => resume step

private def candidates (path : ActiveHeaders) (site : Nat) (resume : Progress → Request)
    (rows : Rows) (state : Progress) : List Row → Request
  | [] => resume state
  | needs :: rest =>
    -- Only a retry needs a snapshot of the starting rows.
    let backup := if rest.isEmpty then {} else rows
    let checked := fun (step : Progress) =>
      match step.rows? with
      | none => candidates path site resume backup step rest
      | some more =>
        if step.room == some 0 then resume step else
          let room := needs.head?.elim 0 (surplus (more.getD site []))
          resume {step with room := some (min room (step.room.getD room))}
    prerequisites path site checked {state with rows? := some rows} needs

/-- Consecutive comparisons can repeat an earlier, tighter inequality.
    Try carrying the goal to that bound before applying its weaker copy. -/
private def Search.tighter (c : Search) (pc : Nat) (edge : Thunk Edge) : Bool := Id.run do
  let .step (.cmp ..) .. := c.code[pc]! | return false
  let [(src,prior)] := c.incoming[pc]! | return false
  let .step (.cmp ..) .. := c.code[src]! | return false
  let [a] := prior.get.rules | return false
  let [b] := edge.get.rules | return false
  return a.before.subsumes b.before

private def predecessors (c : Search) (path : ActiveHeaders) (goal : Form) (finish : Progress → Request) :
    Progress → List (Nat × Thunk Edge) → Request
  | ⟨some rows,latest,m,room⟩, (src,e) :: rest => Id.run do
    let next := if rest.isEmpty then finish else fun step => predecessors c path goal finish step rest
    let options := choices c.code[src]! e goal (c.hints.getD src [])
    -- The checker can forward an established inequality across an edge
    -- that leaves its variables untouched. Avoid a second derivation.
    let free := (options matches _ :: _ :: _) &&
      e.get.writes.any (fun writes => decide (goal.Untouched writes))
    let options := if !free then options
      else if rows[src]?.any (·.entails goal) then [[goal]]
      -- On a cycle, try carrying the bound across earlier accesses
      -- before deriving it from them. The unchanged goal comes last.
      else if !path.isEmpty && ((Access.atInstr c.code[src]!).isSome || c.tighter src e) then
        [goal] :: options.dropLast
      else options
    -- The first edge with one prerequisite can pass its margin directly.
    if room.isNone then
      if let [[need]] := options then return .need path rows src need m next
    return candidates path src next rows ⟨none,latest,m,room⟩ options
  | step, _ => finish step

private def Attempt.miss (m : Attempt) (pc : Nat) (g : Form) (latest := pc) :=
  let seen := m.seen.alter pc fun old => some ((old.getD {}).insert g.terms g.offset)
  Attempt.reject {m with seen} latest

/-- A miss can be reused only if the entire predecessor search stayed below
    its starting PC, where earlier provisional rows cannot affect it. -/
private def request (c : Search) (active : ActiveHeaders) (rows : Rows)
    (pc : Nat) (goal : Form) (m : Attempt) : Request := Id.run do
  let known := rows.getD pc []
  if known.entails goal then return .done ⟨some rows,pc,m,some (surplus known goal)⟩
  if pc == c.scope.start && !c.scope.entry.entails goal then return m.reject pc
  -- A word overflow guard can reduce an access to a demand for
  -- more than UINT64_MAX elements. No native extent can cover it.
  if (goal.terms matches [(.size _,1)]) && goal.offset ≤ -(UInt64.size : Int) then return m.reject pc
  if c.scope.excludes c.hints goal || c.trials.any (·.refutes pc goal) then return m.reject pc
  if (m.roots[pc]?).any goal.subsumes ||
      ((m.seen[pc]?).bind (·[goal.terms]?)).any (goal.offset ≤ ·) then return m.reject pc
  let mut active := active
  let mayCycle := c.firstHeader ≤ pc
  if mayCycle && c.headers.contains pc then
    let header := (pc,goal.terms.map Prod.fst)
    if active.contains header then return m.reject pc
    active := header :: active
  let save? := m.key? pc goal
  let m := if pc < m.first then {m with first := pc} else m
  if let some k := save? then
    if (m.saved[k]?).any goal.subsumes then
      return m.miss pc goal
  -- Only cycles can use the target row while checking predecessors.
  let found := if mayCycle then rows.insert pc (known.offer goal) else rows
  let finish := fun (step : Progress) => Id.run do
    let m := step.attempt
    let latest := max pc step.latest
    let some found := step.rows? | do
      let saved := match save? with
        | some k => if step.latest < pc then m.saved.insert k goal else m.saved
        | none => m.saved
      return Attempt.miss {m with saved} pc goal latest
    let room := if pc == c.scope.start || goal.terms.isEmpty then 0 else step.room.getD 0
    let found := if mayCycle then found else found.insert pc (known.offer goal)
    let more := carry c found pc goal room
    -- An unchanged offer has no extra margin. A backedge or a tighter
    -- proposal may have changed this row, so recover its actual offset.
    let margin := if room == 0 && step.latest < pc then 0 else surplus (more.getD pc []) goal
    return Request.done ⟨some more,latest,m,some margin⟩
  return predecessors c active goal finish ⟨some found,0,m,none⟩ c.incoming[pc]!

private partial def resolve (c : Search) (stack : List (Progress → Request)) : Request → Progress
  | .done result => match stack with
    | [] => result
    | parent :: rest => resolve c rest (parent result)
  | .need path rows pc goal m parent => resolve c (parent::stack) (request c path rows pc goal m)

private def derive (c : Search) (rows : Rows) (pc : Nat) (goal : Form) (m : Attempt) :=
  resolve c [] (request c [] rows pc goal m)

/-- Carry a fixed view length through a loop once. If a later access
    requires a longer prefix, try that bound at the header and access. -/
private def seedExtents (c : Search) (p : CheckedProc) (pcs : Array Nat)
    (goal : Instr → Option Form) : Rows := Id.run do
  let mut rows : Rows := {}
  let mut largest : Std.HashMap Nat (Form × Option Nat) := {}
  for pc in pcs do
    if pc < c.firstHeader then continue
    let some g := p.code[pc]?.bind goal | continue
    let [(.size owner,1)] := g.terms | continue
    let old := largest[owner]?
    if old.all (fun (f,_) => g.offset < f.offset) then
      largest := largest.insert owner (g, old.map fun _ => pc)
  for (_,g,site) in largest do
    if let some pc := site then
      if let some head := (derive c rows c.firstHeader g {}).rows? then
        rows := (derive c head pc g {}).rows?.getD head
  return rows

def establish (p : CheckedProc) (inputs : Frames) (scope : Scope) (hints : Hints)
    (pcs : Array Nat) (goal : Instr → Option Form := fun i => (Access.atInstr i).map Form.fits) :
    Option (Certificate p inputs scope) := do
  guard (!pcs.isEmpty)
  let c := search p inputs scope hints
  let share := pcs.size > 1
  let mut rows := if share && !c.headers.isEmpty then seedExtents c p pcs goal else {}
  -- Share failed roots and bounded misses at closed prefixes. Other
  -- intermediate forms can pair every current index with every earlier one.
  let mut saved := {}
  let mut roots : Std.TreeMap Nat Form := {}
  for pc in pcs do
    if let some g := p.code[pc]?.bind goal then
      let first := if share then pc else 0
      let result := derive c rows pc g {roots,saved,first}
      let m := result.attempt
      saved := m.saved
      -- A failure adds only this root. A success may change earlier
      -- rows and forget earlier root misses. Keep only unchanged prefixes.
      if let some (last,_) := saved.maxEntry? then
        let changed := if result.rows?.isNone then pc else
          min m.first ((roots.minEntry?.map Prod.fst).getD m.first)
        if changed < last/3 then saved := {}
      match result.rows? with
      | some more =>
        rows := more
        -- Only a cycle can use a provisional fact from its own path.
        -- On forward edges an earlier failure is independent of that path.
        if !c.headers.isEmpty then roots := {}
      | none => roots := roots.insert pc g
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
      rows ← (choices p.code[src]! e g []).findSome? fun needs =>
        needs.foldlM (fun found h => (derive c found src h {}).rows?) rows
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
