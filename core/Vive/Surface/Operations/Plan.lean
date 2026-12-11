-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Surface.Operations.Frame

/-! Bind the initial provider and reserve the physical frame and named results. -/
namespace Vive.Surface.Operations.Plan

open Lean

structure Context where
  source : String
  parsed : Syntax
  resolve : Resolve
  initial : Signature
  initialNames : Live
  hidden : Std.HashMap String UInt64
  namedResults : Array String
  tree : Bool

inductive Operand where
  | text (value : String)
  | slot (name : String)
  deriving Inhabited

inductive Line where
  | label (text : String)
  | instruction (words : List Operand)
  deriving Inhabited

structure Build where
  frame : Frame
  lines : Array (Token × Line) := #[]
  locals : Array String := #[]
  ok : Option (Live × Token) := none
  err : Option (Live × Token) := none
  calls : Array Json := #[]
  callLocations : Array Json := #[]
  serial : Nat := 0
  deriving Inhabited

abbrev M := ReaderT Context (StateT Build (Except String))

private def diagnostic (form : Form) (part : String) := match form with
  | .literal => "S_OPERATION"
  | .branch => if part == "SCOPE" then "S_BODY_SCOPE" else "S_BODY_PLAN"
  | .tree => "S_TREE_" ++ part
  | .lexical => "S_LEX_" ++ part

def sourceError (source : String) (form : Form) (t : Token) (part why : String) : Except String α :=
  failAt source t.toSite (diagnostic form part) why

def problem (at_ : Token) (part why : String) : M α := do
  let c ← read
  liftM <| sourceError c.source c.parsed.form at_ part why

def edgeName (yes : Bool) := if yes then "ok" else "err"

def location (source : String) (t : Token) := Json.mkObj <|
  [("line",toJson t.line),("column",toJson t.column)] ++ (if source.isEmpty then [] else [("source",toJson source)])

theorem sizeOf_actions (ts : Array Action) : sizeOf ts = 1 + sizeOf ts.toList := by cases ts; simp

private def resultNames (acts : List Action) (names : Live := {}) : Live :=
  match acts with
  | [] => names
  | action :: rest =>
    let next := match action with
      | .finish _ _ values => values.foldl (fun out (name,_) => name.elim out (out.insert ·.text)) names
      | .call _ _ good bad _ =>
        let yes := resultNames good.toList names
        match bad with
        | none => yes
        | some refusal => resultNames refusal.toList yes
      | _ => names
    resultNames rest next
termination_by sizeOf acts
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals (try simp only [sizeOf_actions]) <;> omega

def selectProvider (source : String) (s : Syntax) (resolve : Resolve) (reserved : String → Bool) : Except String Context := do
  let ["core",name] := s.target.text.splitOn "." | sourceError source s.form s.target "SCOPE" "select one checked Core operation"
  if s.name.text == "core" || s.name.text == "export" || reserved (unitName s.name.text) then
    sourceError source s.form s.name "SCOPE" "private unit name collides with a reserved/provider procedure"
  let tree := s.form == .tree || s.form == .lexical
  let part := if tree then "BIND" else "SCOPE"
  let initial ← (resolve name).tryCatch (sourceError source s.form s.target part)
  let hidden := Analysis.toMapArray s.literals fun (token,value) => (token.text,value)
  if hidden.size != s.literals.size || !initial.roles.all (fun r =>
        (r.coreType == "word") == hidden.contains r.name && (!hidden.contains r.name || (r.entry && r.ok && r.err))) ||
      hidden.size != (initial.roles.filter (·.coreType == "word")).size then
    sourceError source s.form s.target (if s.form == .lexical then "INPUT" else part) "bind every retained word input and no resource role"
  let named := (Live.sorted (resultNames (s.ok.getD #[]).toList)).toArray
  let initialNames := Std.HashSet.ofList (initial.roles.toList.map (·.name))
  return ⟨source,s,resolve,initial,initialNames,hidden,named,tree⟩

def Context.origin (c : Context) := if c.tree then c.parsed.target else c.parsed.name

def inputFrame (c : Context) : Except String (Frame × Live) := do
  let ⟨source,s,resolve,initial,_,hidden,named,_⟩ := c
  let mut frame : Frame := {}
  let mut entry : Live := {}
  -- Number the primary root before the dependent slots that refer to it.
  let ordered := if c.tree then (initial.roles.filter (·.name == initial.root)) ++
    (initial.roles.filter (·.name != initial.root)) else initial.roles
  for f in ordered do
    frame := frame.add ⟨f.name,f.coreType,f.anchor⟩
    if f.entry && !hidden.contains f.name then entry := entry.insert f.name
  for input in s.extra do
    let role ← (resolve input.operation >>= fun op => do
      let some f := op.roles.find? (·.name == input.formal) | throw "selector must name a checked incoming formal"
      if !f.entry || f.name == op.root then throw "select a nonroot incoming formal"
      if f.anchor.isNone || input.anchor.text != initial.root then throw "additional input must bind the exact retained root"
      return f).tryCatch (sourceError source .lexical input.name "INPUT")
    if frame.indices.contains input.name.text then sourceError source s.form input.name "INPUT" "additional input shadows a frame role"
    frame := frame.add ⟨input.name.text,role.coreType,some initial.root⟩
    entry := entry.insert input.name.text
  for n in named do
    if frame.indices.contains n then sourceError source s.form s.name "BIND" "result destination cannot shadow a provider role"
    frame := frame.add ⟨n,"word",none⟩
  return (frame,entry)

end Vive.Surface.Operations.Plan
