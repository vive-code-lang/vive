-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Origin

namespace ViveProofs.Scheduling.Admission.Paths
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (Verifier findFunction Hints)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Definition Declaration)
open Vive.Surface (CheckedFunction CheckedModule Token)

/-- The qualified name includes the caller and the token for
    the invocation. A launch adds the scope token to that path. -/
def qualify (path : String) (pos : Nat × Nat) (name : String) := s!"{path}/{pos.1}:{pos.2}/{name}"

def scopeKey (path : String) (token : Token) := qualify path token.toSite.key token.text

structure Edge where
  position : Nat × Nat
  callee : String
  label : String
  deriving Repr

structure Node where
  label : String
  fn : CheckedFunction
  edges : List Edge

structure Source where
  front : Frontend
  paths : List Node

private def sites (m : CheckedModule) (fn : CheckedFunction) : List ((Nat × Nat) × CheckedFunction) :=
  let rows := fn.exprs.toList.filterMap fun (pos,info) => do
    let .procedure name ← info.call | none
    let worker ← findFunction m name
    guard (worker.effects.contains "spawn")
    return (pos,worker)
  rows.mergeSort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)

/-- Expand the simple paths through procedures with launch
    authority. Recursion refers back to the enclosing invocation.
    Their maximum depth is the number of source procedures. -/
private def paths (m : CheckedModule) (stack : List (String × String)) (label : String) (fn : CheckedFunction) :
    Nat → List Node
  | 0 => []
  | depth+1 => Id.run do
    let stack := (fn.decl.name.text,label)::stack
    let mut callers := #[]
    let mut edges := #[]
    for (pos,child) in sites m fn do
      let name := child.decl.name.text
      let seen := stack.lookup name
      let key := seen.getD (qualify label pos name)
      edges := edges.push ⟨pos,name,key⟩
      if seen.isNone then callers := callers ++ (paths m stack key child depth).toArray
    return ⟨label,fn,edges.toList⟩ :: callers.toList

def source (front : Frontend) (root : String) : Source :=
  let m := front.checked
  let tree := (findFunction m root).elim [] (fun row => paths m [] root row m.functions.size)
  ⟨front,tree⟩

def Source.path (s : Source) (key : String) := s.paths.find? (·.label == key)

def Source.node (s : Source) (key : String) : Option Node :=
  s.path key <|> (findFunction s.front.checked key).map (fun fn => ⟨key,fn,[]⟩)

/-- Each expression keeps its declaration, type, position and
    operands. Its resolved target points into its own call path. -/
def Node.bind (row : Node) :=
  let exprs := row.edges.foldl (fun (m : Vive.Surface.SiteMap Vive.Surface.ExprInfo) e =>
    m.modify e.position fun info => {info with call := some (.procedure e.label)}) row.fn.exprs
  {row.fn with exprs}

def Source.declaration (s : Source) (row : Node) : Result Definition := do
  let d ← Declaration.read s.front.checked.types row.bind (scopeKey row.label)
  return ⟨d,some⟩

def Source.program (s : Source) : Vive.Compiler.Correspondence.Lexical.Borrowed.Program :=
  { find := fun key => (s.node key).bind (fun n => (s.declaration n).toOption) }

def Source.verifier (s : Source) (plan : CheckedFunction → CheckedProc → Result Hints) : Verifier s.program where
  read := fun key =>
    match look : s.node key with
    | none => .error s!"missing lexical call '{key}'"
    | some row => match hit : s.declaration row with
      | .error why => .error why
      | .ok d => .ok (⟨d,by simp [Source.program,look,hit,Except.toOption]⟩,plan row.fn)
  calls := fun key => (s.node key).elim [] (fun row => Verifier.targets row.bind some)
  size := s.front.checked.functions.size + s.paths.length

def Source.symbol (s : Source) (named : String → String) (key : String) :=
  if (s.path key).any (fun n => n.fn.decl.name.text != key) then key else named key

def Source.parents (s : Source) := s.paths.map Node.label

instance : Origin Source where
  program := Source.program
  scopeKey _ := scopeKey
  parents s _ := s.parents
  parent s key := match s.node key with
    | some row => .ok row.fn
    | none => .error s!"missing lexical procedure '{key}'"
  check s graph names key target ds nominal layout _ := do
    let (plan,symbol) ← Vive.Compiler.Correspondence.Lexical.frontendHints s.front names
    Vive.Compiler.Correspondence.Lexical.Borrowed.verify (s.verifier plan) graph (s.symbol symbol) key target ds false nominal layout

end ViveProofs.Scheduling.Admission.Paths
