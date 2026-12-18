-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.History
import Vive.Core.SSA.Saved

/-! Assign names to demanded operands, then resolve parameter aliases. -/
namespace Vive.Core.SSA.Builder

open History (Table Plan)

/-- At a multiway join the edges have one order for all parameters.
    If every block has saved a complete row, its inputs are available
    directly. Otherwise share a plan for reading earlier names. -/
private structure EdgeOrder (cfg : CFG) (pc : Nat) where
  keys : List Edge
  count : Nat
  order : keys = cfg.predecessors[pc]!.reverse
  arity : count = cfg.predecessors[pc]!.length
  plan : Option (Plan cfg cfg.predecessors[pc]! count)

/-- The first site at which the value is available, or zero for an
    unresolved copy. A new chain can reuse the array by advancing
    its starting position past every entry left by the previous chain. -/
private abbrev Cell := Nat × Value

@[inline] private def issued (names : Stored cfg) (pc : Nat) : Definition → Cell
  | .value v => (pc+1,v)
  | .copy i =>
    if cfg.fixedInputs[i]! then (pc+1,.input i)
    else match names.find pc i with
      | some v => (pc+1,v.val)
      | none => (0,.vacant)

private theorem issued_valid (names : Stored cfg) (hit : cfg.effects[pc]!.definition exit i = some d) :
    let t := issued names pc d
    t.1 ≤ pc+1 ∧ (t.1 > 0 → Incoming cfg (.from pc exit) i t.2) := by
  cases d <;> simp only [issued]
  · exact ⟨Nat.le_refl _,fun _ => .write hit⟩
  split
  · rename_i h
    exact ⟨Nat.le_refl _,fun _ => .copied hit (.fixed h)⟩
  split
  · rename_i v h
    exact ⟨Nat.le_refl _,fun _ => .copied hit v.property⟩
  · simp

private def updateCells (names : Stored cfg) (pc : Nat) (cells : Array Cell) (ws : List (Nat × Definition)) :=
  ws.reverse.foldl (fun out item => out.setIfInBounds item.1 (issued names pc item.2)) cells

private theorem updated (names : Stored cfg) (ws : List (Nat × Definition))
    (hit : (updateCells names pc cells ws)[i]? = some t) :
    match ws.lookup i with
    | some d => issued names pc d = t
    | none => cells[i]? = some t := by
  induction ws with
  | nil => exact hit
  | cons w ws ih =>
    rcases w with ⟨j,d⟩
    have eq : updateCells names pc cells ((j,d)::ws) = (updateCells names pc cells ws).setIfInBounds j (issued names pc d) := by
      simp [updateCells,List.foldl_append]
    rw [eq] at hit
    by_cases eq : i = j
    · subst j
      have bound : i < (updateCells names pc cells ws).size := by have := (Array.getElem?_eq_some_iff.mp hit).choose; simpa using this
      simpa [bound,List.lookup] using hit
    · simpa [List.lookup,beq_false_of_ne eq] using ih (by simpa [Ne.symm eq] using hit)

/-- Track the last known value along consecutive instructions when
    each has its immediate predecessor as its sole incoming edge. -/
private structure Cursor (cfg : CFG) (pc : Nat) where
  start : Nat
  cells : Array Cell
  valid : ∀ (i : Nat) t, cells[i]? = some t → t.1 ≤ pc ∧ (t.1 > start → Named cfg pc i t.2)

private def Cursor.init (cfg : CFG) : Cursor cfg 0 :=
  ⟨0,Array.replicate cfg.entry.size (0,.vacant),by
    intro i k hit
    simp [Array.getElem?_replicate] at hit
    simp [←hit.2]⟩

@[inline] private def Cursor.advance (c : Cursor cfg pc) (names : Stored cfg) : Cursor cfg (pc+1) :=
  let reset : Unit → Cursor cfg (pc+1) := fun _ =>
    ⟨pc+1,c.cells,fun i t hit => by
      have bound := (c.valid i t hit).1
      exact ⟨by omega,by omega⟩⟩
  match order : cfg.predecessors[pc+1]?.getD [] with
  | [.from prev exit] =>
    if eq : prev = pc then
      let ws := cfg.effects[pc]!.changes exit
      ⟨c.start,updateCells names pc c.cells ws,by
        have edge : cfg.predecessors[pc+1]! = [.from pc exit] := by
          simpa only [getElem!_def,eq,show (default:List Edge)=[] from rfl] using order
        intro i t hit
        have old := updated names ws hit
        change (match (cfg.effects[pc]!.changes exit).lookup i with
          | some d => issued names pc d = t
          | none => c.cells[i]? = some t) at old
        rw [SiteEffects.lookup_changes] at old
        split at old
        · rename_i d given
          have ok := issued_valid names given
          rw [old] at ok
          exact ⟨ok.1,fun hot => .sole edge (ok.2 (by omega))⟩
        · rename_i keep
          have ok := c.valid _ _ old
          exact ⟨Nat.le_succ_of_le ok.1,fun hot => .sole edge (.kept keep (ok.2 hot))⟩⟩
    else reset ()
  | _ => reset ()

@[inline] private def Cursor.find (c : Cursor cfg pc) (i : Nat) : Option (Name cfg pc i) :=
  match hit : c.cells[i]? with
  | some t => if h : t.1 > c.start then some ⟨t.2,(c.valid _ _ hit).2 h⟩ else none
  | none => none

private def Cursor.complete (c : Cursor cfg pc) : Bool := Id.run do
  for i in [:cfg.entry.size] do
    unless cfg.fixedInputs[i]! || (c.find i).isSome do return false
  return true

private structure Renaming (s : Type) where
  cfg : CFG
  values : ST.Ref s (Stored cfg)
  parameters : ST.Ref s (Parameters cfg)
  parameterReads : ST.Ref s (Array Nat)
  edges : ST.Ref s (Std.DHashMap Nat (EdgeOrder cfg))
  blocks : ST.Ref s (Array (Option ((k : Nat) × Cursor cfg k)))
  history : Thunk (Table cfg)

@[inline] private def Renaming.cached (r : Renaming s) (pc i : Nat) : ST s (Option (Name r.cfg pc i)) := do
  if let some (some ⟨k,c⟩) := (← r.blocks.get)[pc]? then
    if eq : k = pc then return eq ▸ c.find i
  return none

private def Renaming.edgeOrder (r : Renaming s) (pc : Nat) : ST s (EdgeOrder r.cfg pc) := do
  if let some plan := (← r.edges.get).get? pc then return plan
  let incoming := r.cfg.predecessors[pc]!
  let keys := incoming.reverse
  let ready ← r.blocks.get
  let full := fun e => match e with
    | Edge.entry => false
    | .from k _ => (ready[k]?.getD none).isSome
  let tree := if !ready.isEmpty && incoming.all full then none else some (Plan.make r.history.get incoming)
  let plan : EdgeOrder r.cfg pc := ⟨keys,incoming.length,rfl,rfl,tree⟩
  r.edges.modify (·.insert pc plan)
  return plan

private abbrev Sources (cfg : CFG) (i : Nat) (rows : List (Edge × Value)) :=
  ∀ e v, (e,v) ∈ rows → Incoming cfg e i v

-- State the required order as a predicate so recursive reads do not
-- construct a second reversed edge list solely to pass as an index.
private abbrev Rows (cfg : CFG) (i : Nat) (order : List Edge → Prop) :=
  {rows : List (Edge × Value) // order (rows.map Prod.fst) ∧ Sources cfg i rows}

@[inline] private def Renaming.find (r : Renaming s) (pc slot : Nat) :
    ST s (Option (Name r.cfg pc slot)) := do
  let value := (← r.values.get).find pc slot
  if let some v := value then
    if let .param owner _ := v.val then r.parameterReads.modify (·.modify owner (· + 1))
  return value

@[inline] private def Renaming.record (r : Renaming s) (pc slot : Nat) (v : Name r.cfg pc slot) :
    ST s (Name r.cfg pc slot) := do
  r.values.modify (·.record pc slot v)
  return v

/-- An operand is either available or needs an earlier name. Spell
    out ST's result here so Lean can see the recursive continuation. -/
private inductive Lookup (cfg : CFG) (s : Type) (goal : Value → Prop) where
  | done (v : {v // goal v})
  | need (k i : Nat)
      (resume : Name cfg k i → s → EStateM.Result Empty s (Lookup cfg s goal))

private abbrev Request (cfg : CFG) (s : Type) (pc slot : Nat) :=
  Lookup cfg s (Named cfg pc slot)

/-- Each frame carries the continuation and the rest of the stack. -/
private inductive Pending (cfg : CFG) (s : Type) (top : Value → Prop) : (Value → Prop) → Type where
  | root : Pending cfg s top top
  | caller {next here : Value → Prop} (resume : {v // next v} → ST s (Lookup cfg s here))
      (rest : Pending cfg s top here) : Pending cfg s top next

private inductive Origin (cfg : CFG) (goal : Value → Prop) where
  | known (name : {v // goal v})
  | earlier (pc i : Nat) (back : ∀ v, Named cfg pc i v → goal v)

private instance [h : Nonempty {v // goal v}] : Nonempty (Origin cfg goal) := by
  obtain ⟨v⟩ := h
  exact ⟨.known v⟩

@[inline] private def Renaming.source (r : Renaming s) (pc i : Nat)
    (back : ∀ v, Named r.cfg pc i v → goal v) : ST s (Origin r.cfg goal) := do
  if let some v ← r.find pc i then return .known ⟨v.val,back _ v.property⟩
  return .earlier pc i back

@[inline] private def Renaming.copy (r : Renaming s) (pc i : Nat)
    (back : ∀ v, Named r.cfg pc i v → goal v) : ST s (Origin r.cfg goal) := do
  if hold : r.cfg.fixedInputs[i]! then return .known ⟨.input i,back _ (.fixed hold)⟩
  r.source pc i back

/-- Walk unchanged edges in tail position. A copy or a join may need
    a separate lookup before the caller can finish this operand. -/
private partial def Renaming.origin (r : Renaming s) (slot : Nat)
    (edge : Edge) [Nonempty {v // goal v}]
    (back : ∀ {v}, Incoming r.cfg edge slot v → goal v) (useBlock : Bool := false) : ST s (Origin r.cfg goal) := do
  match edge with
  | .entry => return .known ⟨if r.cfg.entry[slot]! then .input slot else .vacant,back .entry⟩
  | .from prev exit =>
    match h : r.cfg.effects[prev]!.definition exit slot with
    | some (.value v) => return .known ⟨v,back (.write h)⟩
    | some (.copy src) =>
      r.copy prev src (fun _ v => back (.copied h v))
    | none =>
      if useBlock then
        if let some v ← r.cached prev slot then return .known ⟨v.val,back (.kept h v.property)⟩
      let k := r.history.get.source prev slot
      let finish := fun v (src : Named r.cfg k.val slot v) => back (.kept h (k.property _ src))
      match order : r.cfg.predecessors[k.val]! with
      | [edge] => return ← Renaming.origin r slot edge (fun src => finish _ (.sole order src))
      | _ => return ← r.source k.val slot finish

@[inline] private def Origin.resolve (origin : Origin cfg goal)
    (next : {v // goal v} → ST s (Request cfg s pc slot)) : ST s (Request cfg s pc slot) :=
  match origin with
  | .known v => next v
  | .earlier k i back => pure (.need k i fun v => next ⟨v.val,back _ v.property⟩)

private def prepend (n : Nat) (es : List Edge) (v : Value) (out : List (Edge × Value)) : List (Edge × Value) :=
  match n,es with
  | n+1,e::rest => prepend n rest v ((e,v)::out)
  | _,_ => out

private theorem prepend_eq : prepend n es v out = (es.take n).reverse.map (·,v) ++ out := by
  induction n generalizing es out <;> cases es <;> simp_all [prepend]

private def Renaming.flat (r : Renaming s) (es : List Edge) (n : Nat)
    (seen : List (Edge × Value)) (done : Sources r.cfg slot seen)
    {order : List Edge → Prop} (ok : order ((es.take n).reverse ++ seen.map Prod.fst))
    (finish : Rows r.cfg slot order → ST s (Request r.cfg s pc slot)) : ST s (Request r.cfg s pc slot) :=
  match n,es with
  | 0,_ => finish ⟨seen,ok,done⟩
  | _+1,[] => finish ⟨seen,ok,done⟩
  | n+1,e::rest => do
    (← r.origin slot e (goal:=Incoming r.cfg e slot) (fun t => t) true).resolve fun v =>
      Renaming.flat r rest n ((e,v.val)::seen) (by simpa [Sources,or_imp,forall_and] using And.intro v.property done)
        (by simpa [List.append_assoc] using ok) finish

private def Renaming.fill (r : Renaming s) (es : List Edge) (n : Nat) (plan : Plan r.cfg es n)
    (seen : List (Edge × Value)) (done : Sources r.cfg slot seen)
    {order : List Edge → Prop} (ok : order ((es.take n).reverse ++ seen.map Prod.fst))
    (finish : Rows r.cfg slot order → ST s (Request r.cfg s pc slot)) : ST s (Request r.cfg s pc slot) := do
  if let some k := plan.source? slot then
    return ← (← r.source k.val slot k.property).resolve fun v =>
      finish ⟨prepend n es v.val seen,by
        rw [prepend_eq]
        refine ⟨by simpa [Function.comp_def] using ok,?_⟩
        simp [Sources,or_imp,forall_and,-List.map_take]
        refine ⟨?_,done⟩
        rintro _ _ k mem rfl rfl
        exact v.property _ mem⟩
  match plan with
  | .run _ => Renaming.flat r es n seen done ok finish
  | .merge (m:=m) (n:=n) (ys:=ys) _ left right split =>
    Renaming.fill r es m left seen done (order:=fun rows => order ((ys.take n).reverse ++ rows)) (by
      rw [List.take_add,←split,List.reverse_append,List.append_assoc] at ok
      exact ok) fun tail =>
      Renaming.fill r ys n right tail.val tail.property.2 tail.property.1 finish

/-- A recursive lookup can have used a provisional parameter before
    this join resolves. Retain its substitution if any slot read it. -/
@[inline] private def Renaming.finish (r : Renaming s) (pc slot before : Nat) (provisional : Name r.cfg pc slot)
    (rows : Rows r.cfg slot (· = r.cfg.predecessors[pc]!.reverse))
    (keep : ST s Unit)
    (result : Option Value) (agrees : (Value.param pc slot).commonBy? Prod.snd rows.val = result) :
    ST s (Request r.cfg s pc slot) := do
  match result with
  | some v =>
    if before != (← r.parameterReads.get)[pc]! then keep
    return .done (← r.record pc slot ⟨v,.common _ rows.property.1 rows.property.2 agrees⟩)
  | none =>
    keep
    return .done provisional

/-- Install the parameter before following backedges. Two-way joins
    can compare and pack their two values directly. -/
private def Renaming.join (r : Renaming s) (pc slot : Nat)
    (order : r.cfg.predecessors[pc]! = later :: prior :: rest) :
    ST s (Request r.cfg s pc slot) := do
  let read (e : Edge) := r.origin slot e (goal := Incoming r.cfg e slot) (fun h => h)
  let key := Value.param pc slot
  let provisional ← r.record pc slot ⟨key,.parameter⟩
  let before := (← r.parameterReads.get)[pc]!
  match shape : rest with
  | next :: tail =>
    let plan ← r.edgeOrder pc
    let inputs := plan.plan.getD (.run none)
    Renaming.fill r r.cfg.predecessors[pc]! plan.count inputs [] (by simp [Sources])
        (order := (· = r.cfg.predecessors[pc]!.reverse)) (by simp [plan.arity]) fun rows =>
      let keep := do
        let p := Parameter.pack key plan.keys plan.count rows.val
        have ok : Supplied r.cfg p := by
          have count : plan.count = plan.keys.length := by simp [plan.arity,plan.order]
          simp only [p,count,plan.order,←rows.property.1,List.length_map]
          exact .pack _ _ _ rows.property.1 rows.property.2
        r.parameters.modify (·.push p ok)
      r.finish pc slot before provisional rows keep (key.commonBy? Prod.snd rows.val) rfl
  | [] =>
    let pair (a : InputName r.cfg prior slot) (b : InputName r.cfg later slot) :=
      let rows : Rows r.cfg slot (· = r.cfg.predecessors[pc]!.reverse) :=
        ⟨[(prior,a.val),(later,b.val)],by simp [order,shape],by
          simpa [Sources,or_imp,forall_and] using And.intro a.property b.property⟩
      let result := key.commonPair? a.val b.val
      let par : Parameter := ⟨key,[prior,later],2,.vacant,{},[a.val,b.val]⟩
      have ok : Supplied r.cfg par := .pack pc slot rows.val rows.property.1 rows.property.2
      r.finish pc slot before provisional rows (r.parameters.modify (·.push par ok)) result
        (by simp [rows,Value.commonBy?,Value.commonPair?,result,key])
    -- Resolve an earlier refusal before the cleanup that follows it.
    if prior matches .from _ .refusal then
      (← read prior).resolve fun a => do
        (← read later).resolve fun b => pair a b
    else
      (← read later).resolve fun b => do
        (← read prior).resolve fun a => pair a b

/-- Intermediate names and actual IR uses share one lookup. Calls
    without a pending join can bind the result directly. -/
@[inline] private def Renaming.locate (r : Renaming s) (pc slot : Nat)
    (bind : Origin r.cfg (Named r.cfg pc slot) → ST s α)
    (finish : Request r.cfg s pc slot → ST s α) : ST s α := do
  let k := r.history.get.source pc slot
  match order : r.cfg.predecessors[k.val]! with
  | [] => bind (.known ⟨.vacant,k.property _ (.orphan order)⟩)
  | [e] => bind (← r.origin slot e (fun src => k.property _ (.sole order src)))
  | _ :: _ :: _ =>
    if eq : k.val = pc then finish (← r.join pc slot (eq ▸ order))
    else bind (← r.source k.val slot k.property)

private def Renaming.query (r : Renaming s) (pc slot : Nat) : ST s (Request r.cfg s pc slot) :=
  r.locate pc slot (fun src => src.resolve fun v => do
    return .done (← r.record pc slot v)) pure

/-- Keep pending reads on an explicit stack. Each caller still sees
    names and provisional parameters in depth-first predecessor order. -/
private partial def Renaming.resume (r : Renaming s)
    (pending : Pending r.cfg s (Named r.cfg pc slot) goal) (req : Lookup r.cfg s goal) :
    ST s (Name r.cfg pc slot) :=
  match req with
  | .done v =>
    match pending with
    | .root => pure v
    | .caller next rest => do Renaming.resume r rest (← next v)
  | .need site home next => do
    match ← r.query site home with
    | .done v => Renaming.resume r pending (← (show ST s _ from next v))
    | child => Renaming.resume r (.caller next pending) child

private def Renaming.read (r : Renaming s) (pc slot : Nat)
    (known : Option (Name r.cfg pc slot) := none) : ST s (Name r.cfg pc slot) := do
  -- No join is open at the start of an actual IR read.
  if let some v := known then return ← r.record pc slot v
  if let some v := (← r.values.get).find pc slot then return v
  match order : r.cfg.predecessors[pc]! with
  | .from prev _ :: _ :: _ :: _ =>
    if ((← r.blocks.get)[prev]?.getD none).isSome then
      if (← r.edgeOrder pc).plan.isNone then return ← r.resume .root (← r.join pc slot order)
  | _ => pure ()
  let bind : Origin r.cfg (Named r.cfg pc slot) → ST s (Name r.cfg pc slot)
    | .known v => r.record pc slot v
    | .earlier k i back => do
      let v ← r.resume .root (← r.query k i)
      r.record pc slot ⟨v.val,back _ v.property⟩
  r.locate pc slot bind (r.resume .root)

/-- Retaining a whole row at the end of a block costs one entry per
    slot. Keep complete rows when that fits within the number of
    instruction boundaries in the block. -/
private def Renaming.saveBlock (names : Renaming s) (pc : Nat) (cursor : Cursor names.cfg pc) : ST s Unit := do
  let span := pc + 2 - names.cfg.heads[pc]!
  if span ≥ names.cfg.entry.size && names.cfg.heads[pc+1]?.getD 0 == pc+1 && cursor.complete then
    names.blocks.modify fun rs =>
      let a := if rs.isEmpty then Array.replicate names.cfg.effects.size none else rs
      a.setIfInBounds pc (some ⟨pc,cursor⟩)

private abbrev Uses := Array (Nat × Nat × Value)

private def gather (names : Renaming s) (pc : Nat) (cursor : Cursor names.cfg pc) (uses : Uses) : ST s Uses := do
  -- Only copies and block parameters can acquire a different storage home.
  -- Remember those uses in source order while their definitions are in hand.
  if h : pc < names.cfg.effects.size then
    let mut homeUses := uses
    for i in names.cfg.effects[pc].reads do
      if names.cfg.fixedInputs[i]! then continue
      let v := (← names.read pc i (cursor.find i)).val
      if v matches .param .. then
        homeUses := homeUses.push (pc,i,v)
      else if let some k := v.home? then
        if k != i && !names.cfg.fixedInputs[k]! then
          match cursor.find k with
          | some u => discard <| names.record pc k u
          | none => homeUses := homeUses.push (pc,i,v)
    names.saveBlock pc cursor
    gather names (pc+1) (cursor.advance (← names.values.get)) homeUses
  else pure uses
termination_by names.cfg.effects.size - pc

def nameValues (cfg : CFG) (size : Nat) : Renamed cfg × Parameter.Batch := runST fun s => do
  let names : Renaming s := ⟨cfg, ← ST.mkRef (Stored.empty size), ← ST.mkRef Parameters.empty,
    ← ST.mkRef (Array.replicate size 0), ← ST.mkRef {},
    ← ST.mkRef #[], Thunk.mk fun _ => Table.compute cfg⟩
  let homeUses ← gather names 0 (Cursor.init cfg) #[]
  let parameters ← names.parameters.get
  let first := parameters.simplify
  for (pc,i,v) in homeUses do
    let value := first.table.resolveParameter v
    if let some other := value.home? then
      if i != other && !cfg.fixedInputs[other]! then discard <| names.read pc other
  let allParams ← names.parameters.get
  let a := if allParams.val.size == parameters.val.size then first else allParams.simplify
  let raw ← names.values.get
  let values := raw.rename a
  let ps := allParams.batch
  let params := if a.table.isEmpty then ps else ps.rename a.table.contains a.table.resolveParameter
  return (values,params)

end Vive.Core.SSA.Builder
