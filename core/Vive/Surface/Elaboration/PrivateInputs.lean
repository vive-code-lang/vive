-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.IntegerOp
import Vive.Surface.Elaboration.Calls
import Vive.Surface.Lanes
import Vive.Surface.Ownership.Signatures
import Vive.Surface.Types.Cases

namespace Vive.Surface.Elaboration.PrivateInputs

/-- Watching only the initial unknowns lets temporary variables join a
    class without creating new work. -/
abbrev Watch := Std.HashMap Var (Std.HashSet Nat)

structure Agenda where
  watch : Watch
  todo : List Nat
  scheduled : Array Bool
  current : Nat := 0

abbrev Earlier (new old : Agenda) :=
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

/-- Each scan uses `Eq work` for `old`. Lean erases the predicate,
    so the proof of progress need not retain the input watch map and schedule. -/
structure Pending (old : Agenda → Prop) where
  queue : Agenda
  progress : ∀ w, old w → Earlier queue w

@[inline] def Pending.keep (p : Pending old) (watch : Watch) (h : watch.size ≤ p.queue.watch.size) :
    Pending old :=
  ⟨{p.queue with watch},by
    intro work start
    have previous := p.progress work start
    unfold Earlier at *
    dsimp only
    omega⟩

def Pending.subscribe (p : Pending old) (i : Var) : Pending old :=
  let current := p.queue.current
  p.keep (p.queue.watch.modify i (·.insert current)) (Nat.le_of_eq Std.HashMap.size_modify)

def Pending.join (p : Pending old) (root child : Var) : Pending old :=
  let w := p.queue.watch
  match has : w[child]? with
  | none => p
  | some deps =>
    let combined := (w.erase child).alter root (fun dst => some (dst.getD {} ∪ deps))
    p.keep combined (by
      have dropped := removeWatch w has
      exact Nat.le_trans Std.HashMap.size_alter_le_size dropped)

def Pending.wake (p : Pending old) (i : Var) : Pending old :=
  let w := p.queue.watch
  match has : w[i]? with
  | none => p
  | some deps =>
    let scheduled := deps.fold (init := (p.queue.todo,p.queue.scheduled)) fun (todo,seen) k =>
      if seen[k]! then (todo,seen) else (k::todo,seen.set! k true)
    ⟨{p.queue with watch := w.erase i, todo := scheduled.1, scheduled := scheduled.2}, by
      intro work start
      apply Or.inl
      have dropped := removeWatch w has
      have prior := p.progress work start
      unfold Earlier w at *
      dsimp only
      omega⟩

structure Data where
  signatures : Std.HashMap String Signature
  templates : Std.HashMap String NumericTemplate := {}
  types : TypeEnv
  locals : Std.HashMap String Var := {}
  forest : Unification.Forest
  tags : Std.HashSet String
  deferred : Std.HashMap Nat (List (Var × Var)) := {}

structure Snapshot (old : Agenda → Prop) extends Data where
  pending : Pending old

abbrev Discover (old : Agenda → Prop) := StateM (Snapshot old)

def allocate (ty : Option Ty := none) : Discover old Var := modifyGet fun q =>
  (q.forest.nodes.size,{q with forest := q.forest.push ty})

def observe (v : Var) : Discover old (Option Ty) := modifyGet fun q =>
  let result := q.forest.find v
  let ty := (Unification.cell result.forest.nodes result.index).type
  let pending := if ty.isNone then q.pending.subscribe result.index else q.pending
  (ty,{q with forest := result.forest,pending})

def learn (a b : Var) : Discover old Unit := modify fun q =>
  let (forest,update) := q.forest.learn a b
  let pending := match update with
    | .unchanged => q.pending
    | .typed i => q.pending.wake i
    | .joined p c => q.pending.join p c
  {q with forest,pending}

def attach (v : Var) (context : Option Var) : Discover old Var := do
  if let some w := context then learn v w
  return v

def annotate (ty : Option Token) : Discover old (Option Var) := do
  if let some t := ty then return some (← allocate (some ((← get).types.annotation t.text)))
  return none

abbrev Scope := Unification.Forest × Std.HashMap String Var

@[inline] def declare (typeAt : Nat → Option Ty) (state : Scope) (name : Token × Nat) : Scope :=
  if name.1.text == "_" then state else
    (state.1.push (typeAt name.2), state.2.insert name.1.text state.1.nodes.size)

/-- An unresolved field still introduces a lexical name. Its fresh cell
    keeps uses in the arm independent of an outer binding until rescan. -/
@[specialize] def bindFields (names : Array Token) (typeAt : Nat → Option Ty) (state : Scope) : Scope :=
  names.zipIdx.foldl (declare typeAt) state

def fields (names : Array Token) (typeAt : Nat → Option Ty) : Discover old Unit :=
  modify fun q =>
    let (forest, locals) := bindFields names typeAt (q.forest, q.locals)
    {q with forest, locals}

def pattern (ty : Option Ty) (tag : Token) (names : Array Token) : Discover old Unit := do
  let env := (← get).types
  let payloads := (ty.bind fun t => (env.alternatives t).find? (fun arm => arm.1 == tag.text)).map (·.2)
  fields names fun i => payloads.bind (·[i]?)

def fieldType (env : TypeEnv) (ty : Ty) (name : String) :=
  ((env.fields ty).find? (·.1 == name)).map Prod.snd

def successType : Ty → Option Ty
  | .result ok _ => some ok
  | _ => none

/-- A projection takes its type from both the receiver and its use.
    Keep the use constraint while waiting for the receiver’s contract. -/
@[inline] def project (receiver : Var) (select : Ty → Option Ty) (expected : Option Var) : Discover old Var := do
  let ty ← observe receiver
  attach (← allocate (ty.bind select)) expected

def probe (expr : Expr) (expected : Option Var := none) (deferTag := false) : Discover old Var := do
  match expr with
  | .name t =>
    let v ← match (← get).locals[t.text]? with | some v => pure v | none => allocate
    attach v expected
  | .literal .. => attach (← allocate) expected
  | .boolean .. => attach (← allocate (some (.named "Bool"))) expected
  | .call n args =>
    let expectedTy ← match expected with | some v => observe v | none => pure none
    let {types := env,tags,templates,signatures,..} := (← get).toData
    if expectedTy.isNone && deferTag && tags.contains n.tagName then return ← allocate
    let scope : Calls.Scope := ⟨env,none,templates,signatures⟩
    match (scope.select expectedTy n).val with
    | .alternative ty i =>
      let fields := (env.alternatives ty)[i]!.2
      for arg in args, field in fields do discard <| probe arg (some (← allocate (some field)))
      return ← attach (← allocate (some ty)) expected
    | .record ty =>
      for a in args, (_,t) in env.fields ty do discard <| probe a (some (← allocate (some t)))
      return ← attach (← allocate (some ty)) expected
    | .conversion ty =>
      for a in args do discard <| probe a
      return ← attach (← allocate (some ty)) expected
    | .template template =>
      -- Discovery follows the same independent binder/result plan as Solve.
      -- A fixed Bool context must never flow backwards into numeric actuals.
      let v ← allocate
      let result ← Calls.slot (@allocate old) v template.resultType
      discard <| attach result expected
      for a in args, closed in template.parameterTypes do
        let formal ← Calls.slot (@allocate old) v closed
        discard <| probe a (some formal) true
      return result
    | .procedure f =>
      for a in args, (_,v,_) in f.params do discard <| probe a (some v) true
      return ← attach f.result expected
    | .unknown =>
      if (Lanes.parse? n).isSome then
        let v ← attach (← allocate) expected
        for arg in args do discard <| probe arg (some v)
        return v
      return ← allocate
  | .field a t =>
    let v ← probe a
    let env := (← get).types
    project v (fieldType env · t.text) expected
  | .unary t a =>
    if t.text == "!" then
      let v ← allocate (some (.named "Bool")); discard <| probe a (some v); attach v expected
    else probe a expected
  | .binary t a b =>
    if ["&&","||"].contains t.text then
      let v ← allocate (some (.named "Bool")); discard <| probe a (some v); discard <| probe b (some v); attach v expected
    else if ["<","<=",">",">=","==","!="].contains t.text then
      let l ← probe a; discard <| probe b (some l); attach (← allocate (some (.named "Bool"))) expected
    else
      let l ← probe a expected
      if (IntegerOp.shift? t.text).isSome then discard <| probe b else discard <| probe b (some l)
      return l
  -- The fallible launch binds the worker result to the observation.
  -- Await reads that same cell, including a Result-valued payload.
  | .propagate _ (.spawn _ body) =>
    if h : body.size = 1 then
      match form : body[0] with
      | .ret _ (some call) => probe call expected
      | _ => allocate
    else allocate
  | .awaitTask _ (.name name) => probe (.name name) expected
  | .propagate _ a => project (← probe a) successType expected
  | .index a _ b => discard <| probe a; discard <| probe b; allocate
  | .window a _ lo hi => discard <| probe lo; discard <| probe hi; probe a
  | .matchValue keyword value arms =>
    let target ← (conditionType? keyword).mapM fun ty => allocate (some ty)
    let input ← probe value target
    let ty ← observe input
    let result ← attach (← allocate) expected
    let visible := (← get).locals
    for _mem : row in arms do
      modify fun q => {q with locals := visible}
      pattern ty row.1 row.2.1
      discard <| probe row.2.2.2 (some result) deferTag
    modify fun q => {q with locals := visible}
    return result
  | .spawn .. | .awaitTask .. => allocate
termination_by sizeOf expr
decreasing_by
  all_goals try decreasing_tactic
  all_goals try
    have sm := Array.sizeOf_lt_of_mem (Array.getElem_mem (xs := body) (i := 0) (by omega))
    simp [form] at sm ⊢
    omega
  all_goals have sm := Array.sizeOf_lt_of_mem _mem
  all_goals rcases row with ⟨_,_,_,_⟩; simp at sm ⊢; omega

def scope (action : Discover old Unit) : Discover old Unit := do
  let vars := (← get).locals
  action
  modify fun q => {q with locals := vars}

def setLocal (t : Token) (v : Var) : Discover old Unit :=
  modify fun q => {q with locals := q.locals.insert t.text v}

/-- An established destination supplies the replacement context. Only
    a copyable replacement can determine an unknown entry contract. -/
def replacement (name : Token) (e : Expr) : Discover old Unit := do
  let some dst := (← get).locals[name.text]? | discard (probe e)
  if let some t ← observe dst then
    discard <| probe e (some (← allocate (some t)))
    return
  let src ← probe e
  modify fun q =>
    let deferred := q.deferred.alter q.pending.queue.current (fun edges => some ((dst, src) :: edges.getD []))
    {q with deferred}

def fieldReplacement (name field : Token) (e : Expr) : Discover old Unit := do
  let base ← ((← get).locals[name.text]?).mapM observe
  let env := (← get).types
  let contract := base.join.bind (fieldType env · field.text)
  discard <| probe e (← contract.mapM (fun t => allocate (some t)))

/-- A later use may anchor a chain of replacements with open
    destinations. Try their equalities together. Only
    a component with a copyable value anchor contributes to the real forest. -/
def replacementTypes (forest : Unification.Forest) (edges : List (Var × Var)) :=
  edges.foldl (fun f pair => (f.learn pair.1 pair.2).1) forest

def observedType (forest : Unification.Forest) (i : Var) :=
  (Unification.cell forest.nodes (forest.find i).index).type

@[csimp] private theorem observedType_eq : observedType = Unification.Forest.readType := by
  funext forest i
  exact (forest.readType_of_path (forest.find i).trace.source).symm

/-- A scalar equation needs no aggregate layout lookup. For a product
    or sum, require a copyable nominal shape before learning from it. -/
@[inline] def valueAnchor (env : TypeEnv) (ty : Ty) :=
  env.isScalar ty || Ownership.Signatures.inferredValue env ty

def valuePair (env : TypeEnv) (trial : Unification.Forest) (edge : Var × Var) : Bool :=
  (observedType trial edge.1).any (fun t => valueAnchor env t && observedType trial edge.2 == some t)

def touchesValue (env : TypeEnv) (forest : Unification.Forest) (edge : Var × Var) : Bool :=
  (observedType forest edge.1).any (valueAnchor env) || (observedType forest edge.2).any (valueAnchor env)

def settleReplacements (edges : List (Var × Var)) : Discover old Unit := do
  let q ← get
  let env := q.types
  if edges.any (touchesValue env q.forest) then
    let trial := replacementTypes q.forest edges
    for edge in edges do
      if valuePair env trial edge then learn edge.1 edge.2

def deferredEdges (q : Data) : List (Var × Var) :=
  q.deferred.fold (fun xs _ edges => edges ++ xs) []

/-- Subscribe under the body that read the replacement, after its
    lexical temporaries have joined the classes of any related formals. -/
def watchReplacements (edges : List (Var × Var)) : Discover old Unit := do
  for (a, b) in edges do
    discard <| observe a
    discard <| observe b

/-- Revisit a replacement under the last known destination contract.
    A tag spelling can also denote an ordinary helper. Resolve all
    independent contexts before propagating replacements. -/
def finishScan (q : Snapshot old) : Snapshot old :=
  if q.deferred.isEmpty then q else
  let localEdges := q.deferred.getD q.pending.queue.current []
  let z := (watchReplacements localEdges q).2
  if z.pending.queue.todo.isEmpty then (settleReplacements (deferredEdges q.toData) z).2 else z

@[specialize] def scanStatement (stmt : Stmt) (out : Var)
    (block : (xs : Array Stmt) → sizeOf xs < sizeOf stmt → Discover old Unit) : Discover old Unit := do
  match stmt with
  | .bind t ann e =>
    let v ← probe e (← annotate ann)
    setLocal t v
  | .assign t e => replacement t e
  | .usingOwner _ t e =>
    let v ← project (← probe e) successType none
    setLocal t v
  | .capture t e => let v ← probe e; setLocal t v
  -- A caller can supply an outcome context even when the returned tag
  -- also names an ordinary declaration. Wait for that context as in a call argument.
  | .ret _ (some e) => discard <| probe e (some out) true
  | .branch e y n =>
    discard <| probe e (some (← allocate (some (.named "Bool"))))
    scope (block y (by simp; omega))
    scope (block n (by simp; omega))
  | .loop e body =>
    discard <| probe e (some (← allocate (some (.named "Bool"))))
    scope (block body (by simp; omega))
  | .count t e body =>
    let v ← probe e
    scope do setLocal t v; block body (by simp; omega)
  | .matchValue _ e arms =>
    let v ← probe e
    let ty ← observe v
    for _sub : (tag, names, body) in arms do scope do
      pattern ty tag names
      block body (by have lt := Array.sizeOf_lt_of_mem _sub; simp at lt ⊢; omega)
  | .patternBind t ns e no =>
    let v ← probe e
    scope (block no (by simp; omega)); pattern (← observe v) t ns
  | .unpack _ names e =>
    let v ← probe e
    let members := (← observe v).map (← get).types.fields |>.getD #[]
    fields names fun i => members[i]?.map (·.2)
  | .store _ i val => discard <| probe i; discard <| probe val
  | .assignField t f e => fieldReplacement t f e
  | .taskScope _ body => scope (block body (by simp; omega))
  | _ => pure ()

def scan (stmts : Array Stmt) (out : Var) : Discover old Unit := do
  for _mem : stmt in stmts do
    scanStatement stmt out (fun nested _ => scan nested out)
termination_by sizeOf stmts
decreasing_by
  have bound := Array.sizeOf_lt_of_mem _mem
  omega

def parameters (f : Signature) : Discover old Unit := do
  for (name,v,_) in f.params do setLocal name v

def visit (decls : Array Decl) (n : Nat) : Discover old Unit := do
  let d := decls[n]!
  let .function fn := d.value | return
  let .statements body := fn.body | return
  let some f := (← get).signatures[d.name.text]? | return
  parameters f
  scan body f.result

def startScan (ctx : Data) (work : Agenda) (n : Nat) (rest : List Nat)
    (next : work.todo = n :: rest) : Snapshot (Eq work) :=
  let queue := {work with current := n,todo := rest,scheduled := work.scheduled.set! n false}
  ⟨{ctx with locals := {}, deferred := ctx.deferred.erase n},
    ⟨queue, by rintro w rfl; exact .inr ⟨rfl, by simp [queue, next]⟩⟩⟩

def advance (decls : Array Decl) (ctx : Data) (work : Agenda) (n : Nat) (rest : List Nat)
    (next : work.todo = n :: rest) : Snapshot (Eq work) :=
  finishScan (visit decls n (startScan ctx work n rest next)).2

/-- A scan can schedule more bodies only after retiring an unresolved
    class. Lexical temporaries may grow without affecting this measure. -/
def run (decls : Array Decl) (ctx : Data) (work : Agenda) : Unification.Forest :=
  match next : work.todo with
  | [] => ctx.forest
  | n :: rest =>
    let scanned := advance decls ctx work n rest next
    run decls scanned.toData scanned.pending.queue
termination_by (work.watch.size,work.todo.length)
decreasing_by
  obtain left | ⟨same,right⟩ := (advance decls ctx work n rest next).pending.progress work rfl
  · exact Prod.Lex.left _ _ left
  · rw [same]
    exact Prod.Lex.right _ right

/-- Eligible cells are identified by the original declaration and formal slot. -/
def resourceSlots (q : Problem) (decls : Array Decl) : Std.HashSet Var := Id.run do
  let mut resourceViews : Std.HashSet Nat := {}
  for d in decls do
    let .function fn := d.value | continue
    unless Ownership.Signatures.privateViewInference d fn do continue
    let some signature := q.signatures[d.name.text]? | continue
    for p in fn.params, (_,v,mode) in signature.params do
      if p.type.isNone && mode == .view then resourceViews := resourceViews.insert v
  return resourceViews

def context (q : Problem) : Data :=
  {signatures := q.signatures,templates := q.templates,types := q.env,forest := q.store.forest,tags := q.tags}

def initial (forest : Unification.Forest) (count : Nat) : Agenda := Id.run do
  let mut watch : Watch := {}
  for (v,i) in forest.nodes.zipIdx do
    if v.type.isNone then watch := watch.insert i {}
  return {watch,todo := List.range count,scheduled := Array.replicate count true}

/-- Scan every body, rescheduling users of newly determined classes. -/
def discover (q : Problem) (decls : Array Decl) : Unification.Forest :=
  run decls (context q) (initial q.store.forest decls.size)

@[inline] def eligible (env : TypeEnv) (slots : Std.HashSet Var) (i : Var) (t : Ty) : Bool :=
  Ownership.Signatures.inferredValue env t ||
    (slots.contains i && Ownership.Signatures.inferredViewResource env t)

def install (q : Problem) (slots : Std.HashSet Var) (forest : Unification.Forest) : Solve Unit := do
  for (i,n) in q.store.forest.nodes.zipIdx do
    if i.type.isNone then
      if let some t := observedType forest n then
        if eligible q.env slots n t then
          specify (Site.atPosition 1 1) n t

end Vive.Surface.Elaboration.PrivateInputs

namespace Vive.Surface.Elaboration

def privateInputs (decls : Array Decl) : Solve Unit := do
  let q ← get
  unless q.store.forest.nodes.any (·.type.isNone) do return
  PrivateInputs.install q (PrivateInputs.resourceSlots q decls) (PrivateInputs.discover q decls)

end Vive.Surface.Elaboration
