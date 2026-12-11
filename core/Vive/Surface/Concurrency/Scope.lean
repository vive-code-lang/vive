-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Tree

namespace Vive.Surface.Concurrency

structure Worker where
  name : Token
  annotation : Option Token
  call : Expr
  deriving Inhabited, Repr

/-- The launch prefix fixes concurrency. The ordinary continuation observes
    the joined children through lexical, single-use names. -/
structure Scope where
  children : Array Worker
  foreground : Option Worker
  tail : Array Stmt
  deriving Inhabited, Repr

def Scope.workers (s : Scope) : Array Worker :=
  s.children ++ s.foreground.toArray

/-- The task syntax has one returned expression per spawn and one
    window per mutable worker. -/
def single? (xs : Array α) : Option α :=
  if xs.size == 1 then xs[0]? else none

def window? (worker : Worker) : Option (Token × Option Token × Token) := do
  let .call _ args := worker.call | none
  let some (.window (.name root) _ lo (.name hi)) := single? (args.filter (fun e => e matches .window ..)) | none
  match lo with
  | .literal _ 0 => return (root,none,hi)
  | .name t => return (root,some t,hi)
  | _ => none

/-- Order the windows by address. Admission must establish identity of their
    roots, each adjacent pair of cuts, and the unchanged final extent. -/
structure Partition where
  root : Token
  cuts : Array (Token × Token × Token)
  extent : Token
  forward : Bool
  deriving Inhabited

def partition? (s : Scope) : Option Partition := do
  let windows ← s.workers.mapM window?
  let forward := windows[0]!.2.1.isNone
  let ordered := if forward then windows else windows.reverse
  let (root,none,first) := ordered[0]! | none
  let mut extent := first
  let mut cuts := #[]
  for (next,lo,hi) in ordered.extract 1 ordered.size do
    let some start := lo | none
    cuts := cuts.push (next,extent,start)
    extent := hi
  return ⟨root,cuts,extent,forward⟩

def checkCapture (path : String) (partitioned : Bool) (arg : Expr) : Except String Unit := do
  unless (arg matches .name .. | .literal .. | .boolean ..) || (partitioned && (arg matches .window ..)) do
    failAt path arg.site "S_UNSUPPORTED" "task captures must be names or literals"

def checkCall (path : String) (value : Expr) (partitioned : Bool) : Except String Unit := do
  let .call _ args := value | failAt path value.site "S_UNSUPPORTED" "a task worker must be a direct Source call"
  for arg in args do checkCapture path partitioned arg

/-- A leading call that depends on an awaited value runs after the join. -/
def awaits : Expr → Bool
  | .awaitTask .. => true
  | .unary _ e | .field e _ | .propagate _ e => awaits e
  | .binary _ a b | .index a _ b => awaits a || awaits b
  | .window a _ b c => awaits a || awaits b || awaits c
  | .call _ args => args.attach.any fun ⟨v,_mem⟩ => awaits v
  | .matchValue _ e arms => awaits e || arms.attach.any fun ⟨(_,_,_,v),_mem⟩ => awaits v
  | _ => false
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have sm := Array.sizeOf_lt_of_mem _mem; simp at sm; omega

/-- Read one propagated launch binding. The first ordinary statement
    ends the launch prefix. -/
def launch? (path : String) (group : Token) (statement : Stmt) : Except String (Option Worker) := do
  let .bind obs none (.propagate _ (.spawn target children)) := statement | return none
  if target.text != group.text then
    failAt path target.toSite "S_SCOPE" "spawn must name its enclosing scope"
  let some (Stmt.ret _ (some call)) := single? children |
    failAt path target.toSite "S_SCOPE" "a spawned body must return one worker call"
  return some ⟨obs,none,call⟩

def launches (path : String) (group : Token) (body : Array Stmt) : Except String (Array Worker) := do
  let mut children := #[]
  for statement in body do
    let some child ← launch? path group statement | break
    children := children.push child
  return children

def foreground? : Stmt → Option Worker
  | .bind name ann call@(.call _ args) => if args.any awaits then none else some ⟨name,ann,call⟩
  | _ => none

def scope (path : String) (group : Token) (body : Array Stmt) : Except String Scope := do
  let children ← launches path group body
  if children.isEmpty then
    failAt path group.toSite "S_SCOPE" "scope must begin by binding (spawn group { return worker(...); })?"
  let foreground := body[children.size]?.bind foreground?
  let i := if foreground.isSome then children.size + 1 else children.size
  let parsed : Scope := ⟨children,foreground,body.extract i body.size⟩
  let partitioned := (partition? parsed).isSome
  for worker in parsed.workers do checkCall path worker.call partitioned
  return parsed

end Vive.Surface.Concurrency
