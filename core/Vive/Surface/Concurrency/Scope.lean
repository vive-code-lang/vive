-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax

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

private def window? (worker : Worker) : Option (Token × Option Token × Token) := do
  let .call _ args := worker.call | none
  let #[.window (.name root) _ lo (.name hi)] := args.filter (fun e => e matches .window ..) | none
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

private def checkCall (path : String) (value : Expr) (partitioned : Bool) : Except String Unit := do
  let .call _ args := value | failAt path value.site "S_UNSUPPORTED" "a task worker must be a direct Source call"
  for arg in args do
    unless (arg matches .name .. | .literal .. | .boolean ..) || (partitioned && (arg matches .window ..)) do
      failAt path arg.site "S_UNSUPPORTED" "task captures must be names or literals"

/-- A leading call that depends on an awaited value runs after the join. -/
private partial def awaits : Expr → Bool
  | .awaitTask .. => true
  | .unary _ e | .field e _ | .propagate _ e => awaits e
  | .binary _ a b | .index a _ b => awaits a || awaits b
  | .window a _ b c => awaits a || awaits b || awaits c
  | .call _ args => args.any awaits
  | .matchValue _ e arms => awaits e || arms.any (fun (_,_,_,v) => awaits v)
  | _ => false

def scope (path : String) (group : Token) (body : Array Stmt) : Except String Scope := do
  let mut launches := #[]
  for statement in body do
    let .bind obs none (.propagate _ (.spawn target children)) := statement | break
    if target.text != group.text then
      failAt path target.toSite "S_SCOPE" "spawn must name its enclosing scope"
    let #[Stmt.ret _ (some call)] := children |
      failAt path target.toSite "S_SCOPE" "a spawned body must return one worker call"
    launches := launches.push (Worker.mk obs none call)
  if launches.isEmpty then
    failAt path group.toSite "S_SCOPE" "scope must begin by binding (spawn group { return worker(...); })?"
  let mut i := launches.size
  let mut foreground := none
  if let some (.bind name ann call@(.call _ args)) := body[i]? then
    unless args.any awaits do
      foreground := some (Worker.mk name ann call)
      i := i+1
  let parsed : Scope := ⟨launches,foreground,body.extract i body.size⟩
  let partitioned := (partition? parsed).isSome
  for worker in parsed.workers do checkCall path worker.call partitioned
  return parsed

end Vive.Surface.Concurrency
