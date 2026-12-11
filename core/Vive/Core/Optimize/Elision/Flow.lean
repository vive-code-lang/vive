-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Certificate

/-! Search backwards for bounds at indexed accesses and loop entries.
    Only the certificate checker can authorize an omission. -/
namespace Vive.Core.Optimizer.Elision

/-- Trial values that vary independently at the indicated input. -/
private structure Sample where
  input : Nat
  left : UInt64
  right : UInt64
  nearby : UInt64

/-- Stay strictly on one side of a literal where the comparison cannot
    change. Use that side only when the opposite outcome exits. -/
private def Sample.restrict (s : Sample) (k : UInt64) (allowed : UInt64 → Bool) : Option Sample :=
  if s.left < k && allowed s.left then some { s with right := min s.right (k-1) }
  else if s.right > k && allowed s.right then some { s with left := max s.left (k+1) }
  else none

private def Sample.varies (s : Sample) := s.left != s.right || s.left != s.nearby

/-- Compose the same input trials through a pure binary expression. Held
    operands may come from any input. Two varying operands must agree on
    which input moves. -/
@[inline] private def Sample.binary? (read : Nat → Option Sample) (fn : Bin) (dst : Nat)
    (a b : Arg) : Option Sample := do
  let operand : Arg → Option Sample
    | .lit k => some ⟨dst,k,k,k⟩
    | .reg i => read i
  let x ← operand a
  let y ← operand b
  if x.input != y.input && x.varies && y.varies then none else
    return ⟨if x.varies then x.input else y.input, fn.eval x.left y.left,
      fn.eval x.right y.right, fn.eval x.nearby y.nearby⟩

private def sampleAt? (graph : SSA.Graph) (free results : Array (Option Sample))
    (pc i : Nat) : Option Sample := do
  if let some s := free[i]?.join then return s
  let .result site _ true ← graph.valueAt? pc i | none
  results[site]?.join

private structure Trials where
  word? : Nat → Nat → Option Sample := fun _ _ => none
  /-- First indexed use of each input in breadth-first order, with the
      owner and a trial extent covering the preceding accesses. -/
  first : Array (Option (Nat × Nat × Nat)) := #[]

private def samples (p : CheckedProc) (order : Array Nat) : Trials := Id.run do
  let fixed := p.graph.fixedInputs
  let mut sizes := fixed.map fun v => if v then some 0 else none
  let mut free := fixed.mapIdx fun i f => if f then some (Sample.mk i 0 0xffffffffffffffff 1) else none
  let mut caps := #[]
  let mut pairs := #[]
  let mut uses := Array.replicate fixed.size 0
  let mut depends := Array.replicate p.code.size false
  for h : pc in [:p.code.size] do
    if let .step (.bin _ _ (.reg i) (.reg j)) .. := p.code[pc] then
      if i != j && fixed[i]?.getD false && fixed[j]?.getD false then
        uses := (uses.modify i (·+1)).modify j (·+1)
        pairs := pairs.push (i,j)
    let .step (.cmp cmp a b) y n := p.code[pc] | continue
    let otherExits (ok : Bool) := p.code[if ok then n else y]! matches .ret _
    if let (.reg i,.reg j) := (a,b) then
      if cmp != .eq && otherExits true && fixed[i]?.getD false && fixed[j]?.getD false then
        caps := caps.push (cmp,i,j)
        continue
    for operand in [a,b] do
      let .reg i := operand | continue
      -- Retain the full search on unknown or coupled operands.
      unless fixed[i]?.getD false do
        let some (.result site _ true) := p.graph.valueAt? pc i | return {}
        match p.code[site]! with
        | .step (.len _ s) .. =>
          let limit := match a,b with
            | .lit k,_ | _,.lit k => some (k.toNat+1)
            | _,_ => none
          sizes := sizes.modify s fun old => old.bind fun n => limit.map (max n)
        | _ => depends := depends.set! site true
        continue
      free := free.modify i fun sample => sample.bind fun s =>
        match a,b with
        | .reg _,.lit k => s.restrict k fun v => otherExits (cmp.eval v k)
        | .lit k,.reg _ => s.restrict k fun v => otherExits (cmp.eval k v)
        | _,_ => none
  -- Follow only the SSA dependencies of computed tests. For a merge or
  -- a reordered dependency retain the full search.
  for i in [:depends.size] do
    let site := depends.size - (i+1)
    if !depends[site]! then continue
    for (v,_) in p.graph.sites[site]!.homes do
      match v with
      | .input i =>
        free := free.setIfInBounds i none
        sizes := sizes.setIfInBounds i none
      | .result prev .. =>
        if prev ≥ site then return {}
        depends := depends.set! prev true
      | .param .. => return {}
      | _ => pure ()
  -- Freeze a common upper bound without imposing an order on its users.
  for (cmp,i,j) in caps do
    let some x := free[i]?.join | return {}
    let some y := free[j]?.join | return {}
    unless cmp.eval x.left y.right do return {}
    let high := if cmp == .lt then y.right - 1 else y.right
    free := free.set! i (some {x with right := min x.right high})
    free := free.set! j (some {y with left := y.right})
  -- Hold the more frequently shared operand fixed on either side.
  for (i,j) in pairs do
    let held := if uses[i]! > uses[j]! then i else j
    free := free.modify held (·.map fun s => {s with right := s.left})
  -- The adjacent trial can still vary when wrapping maps the endpoints
  -- to the same value or reverses their order.
  free := free.map (·.map fun s =>
    {s with nearby := if s.left < s.right then s.left + 1 else s.left})
  let mut results := Array.replicate p.code.size none
  -- Each earlier access fits when its index takes the first trial value.
  -- On the first use of an independent input we may also test the second.
  let mut first := Array.replicate fixed.size none
  for pc in order do
    let read := sampleAt? p.graph free results pc
    if let .step (.bin fn d a b) .. := p.code[pc]! then
      if let some s := Sample.binary? read fn d a b then
        results := results.set! pc (some s)
      continue
    let some a := Access.atInstr p.code[pc]! | continue
    let some extent := sizes[a.owner]?.join | continue
    let index ← match a.index with
      | .lit n => pure n
      | .reg i =>
        let some s := read i | sizes := sizes.setIfInBounds a.owner none; continue
        if first[s.input]!.isNone then first := first.set! s.input (some (pc, a.owner, extent))
        pure s.left
    sizes := sizes.set! a.owner (some (max extent (index.toNat + a.width)))
  return ⟨sampleAt? p.graph free results, first⟩

private structure Search where
  scope : Scope
  hints : Hints
  incoming : Array (List (Nat × Edge))
  headers : Std.HashSet Nat
  trials : Thunk Trials

private def search (p : CheckedProc) (inputs : Frames) (scope : Scope) (hints : Hints) : Search := Id.run do
  let mut incoming := Array.replicate p.code.size []
  let mut headers : Std.HashSet Nat := {}
  let len := p.decl.slots.length
  for h : pc in [:p.code.size] do
    unless scope.member pc do continue
    for (dst,e) in edges len inputs p.code[pc] do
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
      incoming := incoming.modify dst fun edges =>
        let (first,rest) := edges.partition (·.1 == pc)
        first ++ rest
  let trials := Thunk.mk fun _ =>
    if scope.entry.isEmpty && hints.isEmpty then samples p queue else {}
  return ⟨scope,hints,incoming,headers,trials⟩

private def Sample.low (s : Sample) (k : Int) :=
  let v := if s.right ≤ s.left then s.nearby else s.right
  min (k*s.left.toNat) (k*v.toNat)

/-- Impossible residuals and trial values can only decline a search. Every proposed omission
    still needs independently checked predecessor rows. -/
private def Search.refuted (c : Search) (pc : Nat) (g : Form) : Bool := Id.run do
  if c.scope.excludes c.hints g then return true
  let (.word i,k) :: rest := g.terms | return false
  let trials := c.trials.get
  let some x := trials.word? pc i | return false
  match rest with
  | [] => return g.offset + x.low k < 0
  | [(.word j,m)] =>
    let some y := trials.word? pc j | return false
    return x.input != y.input && g.offset + x.low k + y.low m < 0
  | [(.size j,1)] =>
    let some (site,owner,size) := trials.first[x.input]?.join | return false
    return pc == site && j == owner && g.offset + x.low k + size < 0
  | _ => return false

private structure Query (α : Type) where
  pc : Nat
  demand : α
  deriving Ord

/-- Failed searches share an antichain by program counter and linear
    part. If we could not establish an inequality, trying a stronger
    offset on the same path cannot justify the weaker one. Keep only
    the weakest missed offset. Positive evidence always takes priority. -/
private abbrev Misses := Std.TreeMap (Query Terms) Int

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
  unless c.incoming[pc]!.all (fun (src,e) => decide (e.Justifies (rows.getD src []) (c.hints.getD src []) g)) do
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

/-- Return the largest PC visited, including failed alternatives. A miss
    can be reused only if the entire predecessor search stayed below its
    starting PC, where earlier provisional rows cannot affect it. -/
private partial def derive (c : Search) (active : List (Nat × List Variable)) (rows : Rows)
    (pc : Nat) (goal : Form) : StateM Attempt (Option Rows × Nat) := do
  let known := rows.getD pc []
  if known.entails goal then return (some rows,pc)
  if pc == c.scope.start && !c.scope.entry.entails goal then return (none,pc)
  if c.refuted pc goal then return (none,pc)
  let key := Query.mk pc goal.terms
  if ((← get).seen[key]?).any (goal.offset ≤ ·) then return (none,pc)
  let mut active := active
  if c.headers.contains pc then
    let header := (pc,goal.terms.map Prod.fst)
    if active.contains header then return (none,pc)
    active := header :: active
  let save? := (← get).key? pc goal
  if pc < (← get).first then modify fun m => {m with first := pc}
  if let some k := save? then
    if ((← get).saved[k]?).any (fun missed => goal.offset ≤ missed.offset && goal.terms == missed.terms) then
      modify fun m => {m with seen := m.seen.insert key goal.offset}
      return (none,pc)
  let mut latest := 0
  let mut extra : Option Int := if pc == c.scope.start || goal.terms.isEmpty then some 0 else none
  let mut found := rows.insert pc (known.offer goal)
  for (src,edge) in c.incoming[pc]! do
    let mut result := none
    for needs in edge.alternatives goal (c.hints.getD src []) do
      let mut trial := some found
      for g in needs do
        let some prior := trial | break
        let (checked,reached) ← derive c active prior src g
        latest := max latest reached
        trial := checked
      if let some more := trial then
        if extra != some 0 then
          let room := surplus more src needs
          extra := some (min room (extra.getD room))
        result := trial
        break
    let some next := result | do
      modify fun m => {m with
        seen := m.seen.insert key goal.offset
        saved := match save? with
          | some k => if latest < pc then m.saved.insert k goal else m.saved
          | none => m.saved}
      return (none,max pc latest)
    found := next
  return (some (carry c found pc goal (extra.getD 0)),max pc latest)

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
      rows ← (e.alternatives g []).findSome? fun needs =>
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
