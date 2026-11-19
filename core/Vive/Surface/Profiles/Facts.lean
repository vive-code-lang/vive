-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Declarations
import Vive.Surface.Resident.Syntax

namespace Vive.Surface.Profiles

/-- Sites and annotations used to select composition rules, collected from the
    original syntax before imported aliases and provider calls are elaborated. -/
structure BodyFacts where
  count : Option Site := none
  scalarMatch : Option Site := none
  scalarMatches : Array Expr := #[]
  window : Option Site := none
  subscript : Option Site := none
  windowCalls : Array (Token × Site × Bool) := #[]
  scopedOwner : Option Site := none
  fieldUpdate : Option Site := none
  capture : Option Site := none
  localTypes : Array Token := #[]
  deriving Inhabited

mutual
  private partial def exprFacts (s : BodyFacts) : Expr → BodyFacts
    | .window root at_ lo hi => #[root,lo,hi].foldl exprFacts
        {s with window := s.window <|> some at_, subscript := s.subscript <|> some at_}
    | .unary _ e | .propagate _ e | .awaitTask _ e | .field e _ => exprFacts s e
    | .call target xs =>
      xs.foldl (fun a e =>
        let a := match e with
          | .window _ at_ lo hi =>
            {a with windowCalls := a.windowCalls.push (target,at_,(lo matches .literal ..) && (hi matches .literal ..))}
          | _ => a
        exprFacts a e) s
    | .binary _ x y => exprFacts (exprFacts s x) y
    | .index x at_ y => exprFacts (exprFacts {s with subscript := s.subscript <|> some at_} x) y
    | .matchValue t value arms => arms.foldl (fun a (_,_,_,e) => exprFacts a e)
        (exprFacts {s with scalarMatch := s.scalarMatch <|> some t.toSite, scalarMatches := s.scalarMatches.push (.matchValue t value arms)} value)
    | .spawn _ body => body.foldl stmtFacts s
    | .name _ | .literal .. | .boolean .. => s
  private partial def stmtFacts (s : BodyFacts) : Stmt → BodyFacts
    | .count i bound body => body.foldl stmtFacts (exprFacts {s with count := s.count <|> some i.toSite} bound)
    | .usingOwner p _ e => exprFacts {s with scopedOwner := s.scopedOwner <|> some p.toSite} e
    | .capture n e => exprFacts {s with capture := s.capture <|> some n.toSite} e
    | .bind _ ann e => exprFacts {s with localTypes := ann.elim s.localTypes s.localTypes.push} e
    | .assign _ e | .unpack _ _ e => exprFacts s e
    | .assignField n _ e => exprFacts {s with fieldUpdate := s.fieldUpdate <|> some n.toSite} e
    | .ret _ e => e.elim s (exprFacts s)
    | .store n i e => exprFacts (exprFacts {s with subscript := s.subscript <|> some n.toSite} i) e
    | .branch e yes no => no.foldl stmtFacts (yes.foldl stmtFacts (exprFacts s e))
    | .loop e body | .patternBind _ _ e body => body.foldl stmtFacts (exprFacts s e)
    | .taskScope _ body => body.foldl stmtFacts s
    | .matchValue _ e arms => arms.foldl (fun a arm => arm.2.2.foldl stmtFacts a) (exprFacts s e)
    | .transfer _ => s
end

/-- Count syntax local to this function, including nested bodies. -/
def countSite? (body : Array Stmt) : Option Site := (body.foldl stmtFacts {}).count

/-- Expression matches only; ordinary statement matches do not request this profile. -/
def scalarMatchSite? (body : Array Stmt) : Option Site := (body.foldl stmtFacts {}).scalarMatch

/-- Include nested expression matches; caller context is not a purity root. -/
def scalarMatchValues (body : Array Stmt) : Array Expr := (body.foldl stmtFacts {}).scalarMatches

structure FunctionFacts where
  decl : Decl
  fn : FunctionDecl
  facts : BodyFacts
  deriving Inhabited

structure ModuleFacts where
  path : String
  source : ParsedModule
  declared : Std.HashSet String := {}
  resources : Array (Decl × Option Token) := #[]
  sums : Array TypeRef := #[]
  records : Bool := false
  projections : Bool := false
  functions : Array FunctionFacts := #[]
  names : Std.HashMap String Nat := {}
  forwards : Std.HashMap String String := {}
  deriving Inhabited

def unitOf (path : String) (m : ParsedModule) : ModuleFacts := Id.run do
  let mut u : ModuleFacts := {path, source := m}
  for root in m.imports do u := {u with forwards := u.forwards.insert root.alias.text root.path.text}
  for d in m.declarations do
    match d.value with
    | .domain .. => u := {u with declared := u.declared.insert d.name.text}
    | .record _ => u := {u with declared := u.declared.insert d.name.text, records := true}
    | .resource finalizer =>
      -- Resident candidates are not ordinary resource families. This is syntax
      -- only: every candidate still requires the real checked catalog mapping.
      let resources := if Resident.candidateRole m.declarations d then u.resources
        else u.resources.push (d,finalizer)
      u := {u with declared := u.declared.insert d.name.text, resources}
    | .sum alternatives =>
      u := {u with declared := u.declared.insert d.name.text, sums := alternatives.foldl (fun a v => a++v.2) u.sums}
    | .projection .. => u := {u with projections := true}
    | .function f =>
      let facts := match f.body with | .statements body => body.foldl stmtFacts {} | _ => {}
      let head := fun (s : Site) => m.statementHeads[(s.line,s.column)]?.map (·.toSite) |>.getD s
      let facts := {facts with count := facts.count.map head, scopedOwner := facts.scopedOwner.map head}
      u := {u with names := u.names.insert d.name.text u.functions.size, functions := u.functions.push ⟨d,f,facts⟩}
    | .implements .. => pure ()
  return u

def ModuleFacts.function? (u : ModuleFacts) (n : String) : Option FunctionFacts :=
  u.names[n]?.bind (fun i => u.functions[i]?)

def ModuleFacts.fail (u : ModuleFacts) (s : Site) (code msg : String) : Except String α := failAt u.path s code msg

def mentionsType (t : TypeRef) (matchesName : String → Bool) : Bool :=
  match t with
  | .named n => matchesName n.text
  | .result ok err => matchesName ok.text || matchesName err.text
  | .host _ => false

def ModuleFacts.carrier (u : ModuleFacts) (name : String) (t : TypeRef) :=
  !u.declared.contains name && mentionsType t (· == name)

def ModuleFacts.roots (u : ModuleFacts) (name : String) (f : FunctionFacts) :=
  f.fn.params.filter fun p => p.type.any fun t => match t with
    | .named n => n.text == name && !u.declared.contains name
    | _ => false

def FunctionFacts.defined (f : FunctionFacts) := f.fn.body matches .statements ..

def FunctionFacts.external (f : FunctionFacts) :=
  f.fn.body matches .provider .. | .signature

def ModuleFacts.operations (u : ModuleFacts) : Bool :=
  u.functions.any fun f => match f.fn.body with
    | .operation _ => true
    | .forwarding t _ => t.text.startsWith "core." && !u.forwards.contains "core"
    | _ => false

def ModuleFacts.hasHost (u : ModuleFacts) : Bool :=
  u.sums.any (· matches .host _) || u.functions.any fun f => f.fn.params.any (fun p => p.type.any (· matches .host _)) ||
    f.fn.result.any (· matches .host _) || f.facts.localTypes.any (·.text.startsWith "host ")

private def localTypeContains (name : String) (t : Token) :=
  t.text == name || (t.text.startsWith "Result[" && (t.text.drop 7 |>.dropRight 1 |>.splitOn ",").contains name)

def ModuleFacts.viewOutsideParameters (u : ModuleFacts) (name : String) :=
  !u.declared.contains name && (u.sums.any (u.carrier name) || u.functions.any fun f =>
    f.fn.result.any (u.carrier name) || f.facts.localTypes.any (localTypeContains name) ||
    f.fn.params.any fun p => p.type.any fun t => (t matches .result ..) && u.carrier name t)

def ModuleFacts.hasView (u : ModuleFacts) (name : String) :=
  u.viewOutsideParameters name || u.functions.any fun f => !(u.roots name f).isEmpty

structure Graph where
  units : Array ModuleFacts
  byName : Std.HashMap String Nat
  deriving Inhabited

def Graph.ofModules (modules : Array (String × ParsedModule)) : Graph := Id.run do
  let units := modules.map fun (p,m) => unitOf p m
  let mut byName := {}
  for i in [:units.size] do byName := byName.insert units[i]!.source.name.text i
  return ⟨units,byName⟩

def Graph.lookup (g : Graph) (name : String) := g.byName[name]?.bind (fun i => g.units[i]?)

def Graph.site? (g : Graph) (pick : FunctionFacts → Option Site) : Option (ModuleFacts × Site) :=
  g.units.findSome? fun u => u.functions.findSome? fun f => (pick f).map (u,·)

def Graph.sourceBodies (g : Graph) (allowRecords := false) :=
  g.units.all fun u => (allowRecords || !u.records) && u.functions.all (·.defined)

def Graph.root? (g : Graph) : Option ModuleFacts := Id.run do
  let imported := g.units.foldl (fun names u => u.source.imports.foldl
      (fun a i => a.insert i.path.text) names) ({} : Std.HashSet String)
  let roots := g.units.filter (!imported.contains ·.source.name.text)
  return if roots.size == 1 then some roots[0]! else none

def Graph.pair (g : Graph) := g.units.size == 2 && g.units.any (·.source.imports.size == 1) &&
  g.units.any (·.source.imports.isEmpty)

def Graph.target? (g : Graph) (u : ModuleFacts) (n : String) : Option (ModuleFacts × FunctionFacts) := do
  match n.splitOn "." with
  | [member] => return (u,← u.function? member)
  | [qualifier,member] =>
    let target ← g.lookup (← u.forwards[qualifier]?)
    return (target,← target.function? member)
  | _ => none

end Vive.Surface.Profiles
