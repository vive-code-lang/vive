-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Solver
import Vive.Surface.Ownership.Signatures

namespace Vive.Surface.Elaboration

/- Private parameter domains can flow backwards from results and across calls. Scan
   constraints before elaborating overloads and destructuring. Only a named input
   can change; bodies subscribed to that input are the only ones that need revisiting. -/

private structure Snapshot where
  signatures : Std.HashMap String Signature
  templates : Std.HashMap String NumericTemplate := {}
  types : TypeEnv
  locals : Std.HashMap String Var := {}
  parents : Array Variable
  observable : Array Bool
  dependencies : Array (Std.HashSet Nat)
  tags : Std.HashSet String
  todo : List Nat
  scheduled : Array Bool
  current : Nat := 0
  deriving Inhabited

private abbrev Discover := StateM Snapshot

private def cell (ty : Option Ty := none) : Discover Var := do
  let n := (← get).parents.size
  modify fun q => {q with parents := q.parents.push ⟨n,0,ty⟩, observable := q.observable.push false,
                          dependencies := q.dependencies.push {}}
  return n

private partial def find (v : Var) : Discover Var := do
  let p := (← get).parents[v]!.parent
  if p == v then return v
  let r ← find p
  modify fun q => {q with parents := q.parents.modify v ({· with parent := r})}
  return r

private def observe (v : Var) : Discover (Option Ty) := do
  let r ← find v
  let q ← get
  if q.parents[r]!.type.isNone && q.observable[r]! then
    modify fun q => {q with dependencies := q.dependencies.modify r (·.insert q.current)}
  return q.parents[r]!.type

private def wake (watch : Std.HashSet Nat) : Discover Unit := do
  for n in watch do
    unless (← get).scheduled[n]! do
      modify fun q => {q with todo := n :: q.todo, scheduled := q.scheduled.set! n true}

private def learn (a b : Var) : Discover Unit := do
  let i ← find a; let j ← find b
  if i == j then return
  let q ← get
  let x := q.parents[i]!; let y := q.parents[j]!
  -- Ordinary checking reports incompatible uses at their actual source site. This
  -- pass only discovers a previously unknown nominal argument.
  if x.type.isSome && y.type.isSome then return
  if let some ty := x.type <|> y.type then
    let root := if x.type.isSome then j else i
    modify fun q => {q with parents := q.parents.modify root ({· with type := some ty})}
    wake q.dependencies[root]!
  else
    let (p,c) := if x.rank >= y.rank then (i,j) else (j,i)
    let q ← get
    let parents := (q.parents.modify c ({· with parent := p})).modify p fun n =>
      {n with rank := if x.rank == y.rank then n.rank+1 else n.rank}
    let deps := (q.dependencies.set! p (q.dependencies[c]!.fold (fun s i => s.insert i) q.dependencies[p]!)).set! c {}
    set {q with parents,dependencies := deps,observable := q.observable.set! p (q.observable[c]! || q.observable[p]!)}

private def attach (v : Var) (context : Option Var) : Discover Var := do
  if let some w := context then learn v w
  return v

private def annotate (ty : Option Token) : Discover (Option Var) := do
  if let some t := ty then return some (← cell (some ((← get).types.annotation t.text)))
  return none

private partial def probe (expr : Expr) (expected : Option Var := none) (deferTag := false) : Discover Var := do
  match expr with
  | .name t => attach ((← get).locals.getD t.text (← cell)) expected
  | .literal .. => attach (← cell) expected
  | .boolean .. => attach (← cell (some (.named "Bool"))) expected
  | .call n args =>
    let env := (← get).types
    let target ← match expected with | some v => observe v | none => pure none
    if let some ty := target then
      if let some (_,fields) := (env.alternatives ty).find? (fun a => a.1 == n.tagName) then
        for (arg,field) in args.zip fields do discard <| probe arg (some (← cell (some field)))
        return ← cell (some ty)
    if target.isNone && deferTag && (← get).tags.contains n.tagName then
      return ← cell
    let ty := env.asType n.text
    if env.isRecord ty then
      for (a,(_,t)) in args.zip (env.fields ty) do discard <| probe a (some (← cell (some t)))
      return ← attach (← cell (some ty)) expected
    if (env.domain ty).isSome then
      for a in args do discard <| probe a
      return ← attach (← cell (some ty)) expected
    if let some template := (← get).templates[n.text]? then
      -- Discovery follows the same independent binder/result plan as Solve.
      -- A fixed Bool context must never flow backwards into numeric actuals.
      let v <- cell
      let result <- match template.resultType with
        | none => pure v
        | some ty => cell (some ty)
      discard <| attach result expected
      for (a,closed) in args.zip template.parameterTypes do
        let formal ← match closed with | none => pure v | some ty => cell (some ty)
        discard <| probe a (some formal) true
      return result
    if let some f := (← get).signatures[n.text]? then
      for (a,(_,v,_)) in args.zip f.params do discard <| probe a (some v) true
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
    for (tag,names,_,arm) in arms do
      modify fun q => {q with locals := visible}
      if let some ty := ty then
        if let some (_,fields) := ((← get).types.alternatives ty).find? (·.1 == tag.text) then
          for (name,field) in names.zip fields do
            if name.text != "_" then
              let v ← cell (some field)
              modify fun q => {q with locals := q.locals.insert name.text v}
      discard <| probe arm (some result)
    modify fun q => {q with locals := visible}
    return result
  | .spawn .. | .awaitTask .. => cell

private def scope (action : Discover Unit) : Discover Unit := do
  let vars := (← get).locals
  action
  modify fun q => {q with locals := vars}

private def pattern (ty : Option Ty) (tag : Token) (names : Array Token) : Discover Unit := do
  let env := (← get).types
  let fields := (ty.bind fun t => (env.alternatives t).find? (fun t => t.1 == tag.text)).map (·.2)
  for (t,i) in names.zipIdx do
    let v ← cell (fields.bind (·[i]?))
    if t.text != "_" then modify fun q => {q with locals := q.locals.insert t.text v}

private partial def scan (stmts : Array Stmt) (out : Var) : Discover Unit := do
  for stmt in stmts do
    match stmt with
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
      for (t,ns,xs) in arms do scope do pattern ty t ns; scan xs out
    | .patternBind t ns e no =>
      let v ← probe e
      scope (scan no out); pattern (← observe v) t ns
    | .unpack _ names e =>
      let v ← probe e
      let fields := (← observe v).map (← get).types.fields |>.getD #[]
      for (n,(_,f)) in names.zip fields do
        let v ← cell (some f)
        if n.text != "_" then modify fun q => {q with locals := q.locals.insert n.text v}
    | .store _ i val => discard <| probe i; discard <| probe val
    | .assignField _ _ e => discard <| probe e
    | .taskScope _ body => scope (scan body out)
    | _ => pure ()

def privateInputs (decls : Array Decl) : Solve Unit := do
  let q ← get
  unless q.parents.any (·.type.isNone) do return
  let mut resourceViews : Std.HashSet Nat := {}
  for d in decls do
    let .function fn := d.value | continue
    unless Ownership.Signatures.privateViewInference q.env d fn do continue
    let some signature := q.signatures[d.name.text]? | continue
    for p in fn.params, (_,v,mode) in signature.params do
      if p.type.isNone && mode == .view then resourceViews := resourceViews.insert v
  let run : Discover Unit := do
    while !(← get).todo.isEmpty do
      let n :: rest := (← get).todo | break
      let d := decls[n]!
      modify fun st => {st with current := n,todo := rest,scheduled := st.scheduled.set! n false, locals := {}}
      let .function fn := d.value | continue
      let .statements body := fn.body | continue
      let some f := q.signatures[d.name.text]? | continue
      for (name,v,_) in f.params do modify fun st => {st with locals := st.locals.insert name.text v}
      scan body f.result
  let start : Snapshot := {signatures := q.signatures,templates := q.templates,types := q.env,parents := q.parents,tags := q.tags,
                           observable := Array.replicate q.parents.size true,dependencies := Array.replicate q.parents.size {},
                           todo := List.range decls.size,scheduled := Array.replicate decls.size true}
  let (_,st) := run.run start
  for (i,n) in q.parents.zipIdx do
    if i.type.isNone then
      let (r,_) := (find n).run st
      if let some t := st.parents[r]!.type then
        let hasOwner := fun ty => q.env.isResource ty || (q.env.fields ty).any (q.env.isResource ·.2)
        let copyable := !hasOwner t && !(q.env.alternatives t).any (·.2.any hasOwner)
        if (copyable && (q.env.isRecord t || q.env.isOutcome t || q.env.isScalar t)) ||
            (resourceViews.contains n && Ownership.Signatures.inferredViewResource q.env t) then
          specify (Site.atPosition 1 1) n t

end Vive.Surface.Elaboration
