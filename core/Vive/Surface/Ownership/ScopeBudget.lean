-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Model

namespace Vive.Surface.Ownership

/-! Source admission charges the equivalent ordinary matches, lexical continuations, and
    cleanup in their construction order. The compiler can lower a first-class scope directly
    without allocating the expanded syntax merely to enforce this bound. -/
namespace ScopeBudget

private structure Context where
  path : String
  heads : StatementHeads
  checked : CheckedFunction
  types : TypeEnv
  plan : FunctionPlan
  raw : Bool
  mixed : Bool

private abbrev Counter := StateT Nat (Except String)

private def charge (c : Context) (s : Site) (nodes := 1) : Counter Unit := do
  let count := (← get) + nodes
  if count > 8192 then
    let phase := if c.raw then "pattern snapshots exceed" else "expansion exceeds"
    liftM <| failAt c.path s "S_LIMIT" s!"failure-scope {phase} 8192 syntax nodes"
  set count

private def head (c : Context) (s : Stmt) :=
  (c.heads[s.site.key]?.map (·.toSite)).getD s.site

private def cleanup (exit : FailureExit) : Nat :=
  -- The final return of the carried error costs three nodes. Each closing match
  -- costs five; replacing the error also binds its caught value to the carry.
  exit.cleanup.foldl (fun n d => n + if d.policy == some .replace then 7 else 5) 3

private def bodyFlags (stmts : Array Stmt) : Bool × Bool := Id.run do
  let mut bodies := [stmts]
  let mut marked := false
  let mut pattern := false
  while !bodies.isEmpty do
    let body := bodies.head!
    let rest := bodies.tail!
    bodies := rest
    for s in body do
      match s with
      | .usingOwner .. => marked := true
      | .patternBind _ _ _ f => pattern := true; bodies := f :: bodies
      | .matchValue _ _ arms => bodies := arms.toList.map (·.2.2) ++ bodies
      | .branch _ a b => bodies := a :: b :: bodies
      | .loop _ b | .count _ _ b | .taskScope _ b => bodies := b :: bodies
      | _ => pure ()
  return (marked,pattern)

mutual
  private partial def expr (c : Context) (e : Expr) : Counter Unit := do
    if c.raw then charge c e.site
    match e with
    | .unary _ x | .field x _ | .awaitTask _ x | .propagate _ x => expr c x
    | .binary _ x y | .index x _ y => expr c x; expr c y
    | .window a _ b z => expr c a; expr c b; expr c z
    | .call _ xs => xs.forM (expr c)
    | .matchValue _ value arms =>
      expr c value
      for (tag,names,_,arm) in arms do
        charge c tag.toSite (1+names.size)
        expr c arm
    | .spawn _ body => countBlock c body.toList
    | _ => pure ()
    unless c.raw do charge c e.site

  private partial def countBlock (c : Context) (stmts : List Stmt) : Counter Unit := do
    let mut tail := stmts
    while !tail.isEmpty do
      let st := tail.head!
      let more := tail.tail!
      tail := more
      let at_ := head c st
      if c.raw then charge c at_
      if !c.raw then
        match st with
        | .usingOwner _ _ e =>
          expr c e
          -- The acquisition's Err arm precedes the continuing Ok arm. A nested
          -- acquisition may itself refuse while an outer owner still needs cleanup.
          let refusal := (c.plan.failures[st.site.key]?.map (fun f => 2 + cleanup f)).getD 3
          charge c at_ (refusal + 1)
          countBlock c more
          charge c at_ 2
          return
        | .patternBind tag _ e fallback =>
          let alternatives := c.types.alternatives (c.checked.info e).type
          if c.mixed then
            for (name,_) in alternatives do
              if name == tag.tagName then
                charge c at_
                countBlock c more
              else
                countBlock c fallback.toList
                charge c at_
            expr c e
            charge c at_
            return
          else
            expr c e
            for (name,_) in alternatives do
              charge c at_
              if name != tag.tagName then countBlock c fallback.toList
            charge c at_
            continue
        | .ret _ (some (.call tag args)) =>
          if tag.tagName == "Err" then
            if let some f := c.plan.failures[st.site.key]? then
              args.forM (expr c)
              charge c at_ (1 + cleanup f)
              continue
        | _ => pure ()
        let rhs := match st with | .bind _ _ e | .assign _ e | .assignField _ _ e => some e | _ => none
        if let some (.propagate question value) := rhs then
          if let some f := c.plan.failures[question.toSite.key]? then
            countBlock c more
            if !(st matches .bind ..) then charge c at_ 2
            charge c at_ (2 + cleanup f)
            expr c value
            charge c at_
            return
      match st with
      | .bind _ _ e | .assign _ e | .assignField _ _ e | .capture _ e | .unpack _ _ e
      | .usingOwner _ _ e => expr c e
      | .store _ a b => expr c a; expr c b
      | .ret _ e => e.forM (expr c)
      | .branch e a b => expr c e; countBlock c a.toList; countBlock c b.toList
      | .loop e b | .count _ e b | .patternBind _ _ e b => expr c e; countBlock c b.toList
      | .matchValue _ e arms =>
        expr c e
        for (tag,_,b) in arms do
          if c.raw then charge c tag.toSite
          countBlock c b.toList
          unless c.raw do charge c tag.toSite
      | .taskScope _ b => countBlock c b.toList
      | .transfer _ => pure ()
      unless c.raw do charge c at_
end

private structure Body where
  path : String
  heads : StatementHeads
  function : CheckedFunction
  plan : FunctionPlan
  stmts : Array Stmt
  marked : Bool
  pattern : Bool

end ScopeBudget

open ScopeBudget in
/-- The shared graph budget applies when any admitted function opens a failure scope. -/
def scopeCost (units : Array (String × ParsedModule)) (checked : CheckedModule)
    (plans : Array Plan) : Except String Nat := do
  if plans.isEmpty then return 0
  let types := checked.types
  let heads := Std.HashMap.ofList <| units.toList.map fun (path,m) => (path,m.statementHeads)
  let mut bodies := #[]
  for f in checked.functions do
    let .function decl := f.decl.value | continue
    let .statements stmts := decl.body | continue
    let (marked,pattern) := bodyFlags stmts
    let plan := (plans.findSome? fun p => p.functions[f.decl.name.text]?).getD {}
    bodies := bodies.push (⟨f.path,heads.getD f.path {},f,plan,stmts,marked,pattern⟩ : Body)
  if !bodies.any (·.marked) then return 0
  let count := fun raw => (do
    for b in bodies do
      if !raw || b.pattern then
        countBlock ⟨b.path,b.heads,b.function,types,b.plan,raw,b.marked⟩ b.stmts.toList : Counter Unit)
  discard <| (count true).run 0
  return (← (count false).run 0).2

end Vive.Surface.Ownership
