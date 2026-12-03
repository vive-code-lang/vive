-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Calls
import Vive.Surface.Ownership.Signatures

namespace Vive.Surface.Elaboration

/-- Watching only the initial unknowns lets temporary variables join a
    class without creating new work. -/
private abbrev Watch := Std.HashMap Var (Std.HashSet Nat)

private structure Agenda where
  watch : Watch
  todo : List Nat
  scheduled : Array Bool
  current : Nat := 0

private abbrev Earlier (new old : Agenda) :=
  new.watch.size < old.watch.size ∨ (new.watch.size = old.watch.size ∧ new.todo.length < old.todo.length)

private theorem watched (w : Watch) (has : w[k]? = some deps) : k ∈ w := by
  rw [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,has]
  rfl

private theorem removeWatch (w : Watch) (has : w[k]? = some deps) :
    (w.erase k).size < w.size := by
  have pair : (k,deps) ∈ w.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr has
  have positive : 0 < w.size := by simpa using List.length_pos_of_mem pair
  rw [Std.HashMap.size_erase,if_pos (watched w has)]
  omega

private structure Pending (old : Agenda) where
  queue : Agenda
  progress : Earlier queue old

private def Pending.keep (p : Pending old) (watch : Watch) (h : watch.size ≤ p.queue.watch.size) :
    Pending old :=
  ⟨{p.queue with watch},by
    have previous := p.progress
    unfold Earlier at *
    dsimp only
    omega⟩

private def Pending.subscribe (p : Pending old) (i : Var) : Pending old :=
  let w := p.queue.watch
  match has : w[i]? with
  | none => p
  | some deps =>
    p.keep (w.insert i (deps.insert p.queue.current)) (by
      rw [Std.HashMap.size_insert,if_pos (watched w has)]
      exact Nat.le_refl _)

private def Pending.join (p : Pending old) (root child : Var) : Pending old :=
  let w := p.queue.watch
  match has : w[child]? with
  | none => p
  | some deps =>
    let union := deps.fold (fun s i => s.insert i) (w.getD root {})
    p.keep ((w.erase child).insert root union) (by
      have dropped := removeWatch w has
      exact Nat.le_trans Std.HashMap.size_insert_le dropped)

private def Pending.wake (p : Pending old) (i : Var) : Pending old :=
  let w := p.queue.watch
  match has : w[i]? with
  | none => p
  | some deps =>
    let scheduled := deps.fold (init := (p.queue.todo,p.queue.scheduled)) fun (todo,seen) k =>
      if seen[k]! then (todo,seen) else (k::todo,seen.set! k true)
    ⟨{p.queue with watch := w.erase i, todo := scheduled.1, scheduled := scheduled.2}, by
      apply Or.inl
      have dropped := removeWatch w has
      have prior := p.progress
      unfold Earlier w at *
      dsimp only
      omega⟩

private structure Data where
  signatures : Std.HashMap String Signature
  templates : Std.HashMap String NumericTemplate := {}
  types : TypeEnv
  locals : Std.HashMap String Var := {}
  forest : Unification.Forest
  tags : Std.HashSet String

private structure Snapshot (old : Agenda) extends Data where
  pending : Pending old

private abbrev Discover (old : Agenda) := StateM (Snapshot old)

private def cell (ty : Option Ty := none) : Discover old Var := modifyGet fun q =>
  (q.forest.nodes.size,{q with forest := q.forest.push ty})

private def observe (v : Var) : Discover old (Option Ty) := modifyGet fun q =>
  let result := q.forest.find v
  let ty := (Unification.cell result.forest.nodes result.index).type
  let pending := if ty.isNone then q.pending.subscribe result.index else q.pending
  (ty,{q with forest := result.forest,pending})

private def learn (a b : Var) : Discover old Unit := modify fun q =>
  let (forest,update) := q.forest.learn a b
  let pending := match update with
    | .unchanged => q.pending
    | .typed i => q.pending.wake i
    | .joined p c => q.pending.join p c
  {q with forest,pending}

private def attach (v : Var) (context : Option Var) : Discover old Var := do
  if let some w := context then learn v w
  return v

private def annotate (ty : Option Token) : Discover old (Option Var) := do
  if let some t := ty then return some (← cell (some ((← get).types.annotation t.text)))
  return none

namespace PrivateInputs

abbrev Scope := Unification.Forest × Std.HashMap String Var

@[inline] def declare (typeAt : Nat → Option Ty) (state : Scope) (name : Token × Nat) : Scope :=
  if name.1.text == "_" then state else
    (state.1.push (typeAt name.2), state.2.insert name.1.text state.1.nodes.size)

/-- An unresolved field still introduces a lexical name. Its fresh cell
    keeps uses in the arm independent of an outer binding until rescan. -/
@[specialize] def bindFields (names : Array Token) (typeAt : Nat → Option Ty) (state : Scope) : Scope :=
  names.zipIdx.foldl (declare typeAt) state

end PrivateInputs

private def fields (names : Array Token) (typeAt : Nat → Option Ty) : Discover old Unit :=
  modify fun q =>
    let (forest, locals) := PrivateInputs.bindFields names typeAt (q.forest, q.locals)
    {q with forest, locals}

private def pattern (ty : Option Ty) (tag : Token) (names : Array Token) : Discover old Unit := do
  let env := (← get).types
  let payloads := (ty.bind fun t => (env.alternatives t).find? (fun arm => arm.1 == tag.text)).map (·.2)
  fields names fun i => payloads.bind (·[i]?)

private def probe (expr : Expr) (expected : Option Var := none) (deferTag := false) : Discover old Var := do
  match expr with
  | .name t =>
    let v ← match (← get).locals[t.text]? with | some v => pure v | none => cell
    attach v expected
  | .literal .. => attach (← cell) expected
  | .boolean .. => attach (← cell (some (.named "Bool"))) expected
  | .call n args =>
    let expectedTy ← match expected with | some v => observe v | none => pure none
    let q ← get
    if expectedTy.isNone && deferTag && q.tags.contains n.tagName then return ← cell
    let env := q.types
    let scope : Calls.Scope := ⟨env,none,q.templates,q.signatures⟩
    let target := (scope.select expectedTy n).val
    if let .alternative ty i := target then
      let fields := (env.alternatives ty)[i]!.2
      for arg in args, field in fields do discard <| probe arg (some (← cell (some field)))
      return ← cell (some ty)
    if let .record ty := target then
      for a in args, (_,t) in env.fields ty do discard <| probe a (some (← cell (some t)))
      return ← attach (← cell (some ty)) expected
    if let .conversion ty := target then
      for a in args do discard <| probe a
      return ← attach (← cell (some ty)) expected
    if let .template template := target then
      -- Discovery follows the same independent binder/result plan as Solve.
      -- A fixed Bool context must never flow backwards into numeric actuals.
      let v ← cell
      let result ← Calls.slot (@cell old) v template.resultType
      discard <| attach result expected
      for a in args, closed in template.parameterTypes do
        let formal ← Calls.slot (@cell old) v closed
        discard <| probe a (some formal) true
      return result
    if let .procedure f := target then
      for a in args, (_,v,_) in f.params do discard <| probe a (some v) true
      return ← attach f.result expected
    return ← cell
  | .field a t =>
    let v ← probe a
    let some typ ← observe v | return ← cell
    let f := ((← get).types.fields typ).find? (fun x => x.1 == t.text)
    return ← attach (← cell (f.map (·.2))) expected
  | .unary t a =>
    if t.text == "!" then
      let v ← cell (some (.named "Bool")); discard <| probe a (some v); attach v expected
    else probe a expected
  | .binary t a b =>
    if ["&&","||"].contains t.text then
      let v ← cell (some (.named "Bool")); discard <| probe a (some v); discard <| probe b (some v); attach v expected
    else if ["<","<=",">",">=","==","!="].contains t.text then
      let l ← probe a; discard <| probe b (some l); attach (← cell (some (.named "Bool"))) expected
    else
      let l ← probe a expected
      if ["<<",">>"].contains t.text then discard <| probe b else discard <| probe b (some l)
      return l
  | .propagate _ a =>
    let v ← probe a
    if let some (.result ty _) ← observe v then return ← attach (← cell (some ty)) expected
    return ← cell
  | .index a _ b => discard <| probe a; discard <| probe b; cell
  | .window a _ lo hi => discard <| probe lo; discard <| probe hi; probe a
  | .matchValue _ value arms =>
    let input ← probe value
    let ty ← observe input
    let result ← attach (← cell) expected
    let visible := (← get).locals
    for _mem : row in arms do
      modify fun q => {q with locals := visible}
      pattern ty row.1 row.2.1
      discard <| probe row.2.2.2 (some result)
    modify fun q => {q with locals := visible}
    return result
  | .spawn .. | .awaitTask .. => cell
termination_by sizeOf expr
decreasing_by
  all_goals try decreasing_tactic
  all_goals have sm := Array.sizeOf_lt_of_mem _mem
  all_goals rcases row with ⟨_,_,_,_⟩; simp at sm ⊢; omega

private def scope (action : Discover old Unit) : Discover old Unit := do
  let vars := (← get).locals
  action
  modify fun q => {q with locals := vars}

private def scan (stmts : Array Stmt) (out : Var) : Discover old Unit := do
  for _mem : stmt in stmts do
    match _branch : stmt with
    | .bind t ann e =>
      let v ← probe e (← annotate ann)
      modify fun q => {q with locals := q.locals.insert t.text v}
    | .assign t e =>
      -- Replacement constrains its RHS when the incoming contract is known. It
      -- cannot select the missing entry type of a private aggregate parameter.
      let ty ← ((← get).locals[t.text]?).mapM observe
      discard <| probe e (← ty.join.mapM (fun t => cell (some t)))
    | .usingOwner _ t e =>
      let acquired ← probe e
      let ok := match ← observe acquired with | some (.result owner _) => some owner | _ => none
      let v ← cell ok
      modify fun q => {q with locals := q.locals.insert t.text v}
    | .capture t e => let v ← probe e; modify fun q => {q with locals := q.locals.insert t.text v}
    | .ret _ (some e) => discard <| probe e (some out)
    | .branch e y n => discard <| probe e (some (← cell (some (.named "Bool")))); scope (scan y out); scope (scan n out)
    | .loop e body => discard <| probe e (some (← cell (some (.named "Bool")))); scope (scan body out)
    | .count t e body =>
      let v ← probe e
      scope do modify (fun q => {q with locals := q.locals.insert t.text v}); scan body out
    | .matchValue _ e arms =>
      let v ← probe e
      let ty ← observe v
      for _sub : row in arms do scope do pattern ty row.1 row.2.1; scan row.2.2 out
    | .patternBind t ns e no =>
      let v ← probe e
      scope (scan no out); pattern (← observe v) t ns
    | .unpack _ names e =>
      let v ← probe e
      let members := (← observe v).map (← get).types.fields |>.getD #[]
      fields names fun i => members[i]?.map (·.2)
    | .store _ i val => discard <| probe i; discard <| probe val
    | .assignField _ _ e => discard <| probe e
    | .taskScope _ body => scope (scan body out)
    | _ => pure ()
termination_by sizeOf stmts
decreasing_by
  all_goals have bound := Array.sizeOf_lt_of_mem _mem
  all_goals simp [_branch] at bound
  all_goals try omega
  all_goals have sm := Array.sizeOf_lt_of_mem _sub
  all_goals rcases row with ⟨_,_,_⟩; simp at sm ⊢; omega

private def visit (decls : Array Decl) (n : Nat) : Discover old Unit := do
  let d := decls[n]!
  let .function fn := d.value | return
  let .statements body := fn.body | return
  let some f := (← get).signatures[d.name.text]? | return
  for (name,v,_) in f.params do modify fun st => {st with locals := st.locals.insert name.text v}
  scan body f.result

private def advance (decls : Array Decl) (ctx : Data) (work : Agenda) (n : Nat) (rest : List Nat)
    (next : work.todo = n :: rest) : Snapshot work :=
  let queue := {work with current := n,todo := rest,scheduled := work.scheduled.set! n false}
  let start : Snapshot work := ⟨{ctx with locals := {}},⟨queue,.inr ⟨rfl,by simp [queue,next]⟩⟩⟩
  (visit decls n start).2

/-- A scan can schedule more bodies only after retiring an unresolved
    class. Lexical temporaries may grow without affecting this measure. -/
private def run (decls : Array Decl) (ctx : Data) (work : Agenda) : Unification.Forest :=
  match next : work.todo with
  | [] => ctx.forest
  | n :: rest =>
    let scanned := advance decls ctx work n rest next
    run decls scanned.toData scanned.pending.queue
termination_by (work.watch.size,work.todo.length)
decreasing_by
  obtain left | ⟨same,right⟩ := (advance decls ctx work n rest next).pending.progress
  · exact Prod.Lex.left _ _ left
  · rw [same]
    exact Prod.Lex.right _ right

def privateInputs (decls : Array Decl) : Solve Unit := do
  let q ← get
  unless q.store.forest.nodes.any (·.type.isNone) do return
  let mut resourceViews : Std.HashSet Nat := {}
  for d in decls do
    let .function fn := d.value | continue
    unless Ownership.Signatures.privateViewInference d fn do continue
    let some signature := q.signatures[d.name.text]? | continue
    for p in fn.params, (_,v,mode) in signature.params do
      if p.type.isNone && mode == .view then resourceViews := resourceViews.insert v
  let ctx : Data := {signatures := q.signatures,templates := q.templates,types := q.env,forest := q.store.forest,tags := q.tags}
  let mut watch : Watch := {}
  for (v,i) in q.store.forest.nodes.zipIdx do
    if v.type.isNone then watch := watch.insert i {}
  let forest := run decls ctx {watch,todo := List.range decls.size,scheduled := Array.replicate decls.size true}
  for (i,n) in q.store.forest.nodes.zipIdx do
    if i.type.isNone then
      let found := forest.find n
      if let some t := (Unification.cell forest.nodes found.index).type then
        let copyable := (Ownership.coreType? q.env t).isNone && !q.env.hasResident t
        if (copyable && (q.env.isRecord t || q.env.isOutcome t || q.env.isScalar t)) ||
            (resourceViews.contains n && Ownership.Signatures.inferredViewResource q.env t) then
          specify (Site.atPosition 1 1) n t

end Vive.Surface.Elaboration
