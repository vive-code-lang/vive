-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Frame
import Vive.Compiler.Correspondence.Origins
import Vive.Core.Check.Elaboration

/-! Read the same lexical places and arguments as the framed parser.
    Continuations remain symbolic until a separate translation check. -/
namespace Vive.Compiler.Correspondence.Frame
open Core

private def Source.typeArguments (s : Source) (ts : List String) : Result (List Ty) := do
  let scope ← s.environment.calls.aliasScope.elim (pure {}) (·.get)
  let types ← ts.mapM (scope.resolve s.params)
  return types.map (·.subst (s.params.zip s.inst))

def Source.invocation (s : Source) (target : String) : Result (String × List Ty) := do
  let (n,ts) ← Surface.Frame.qualifiedApplication (s.types.call target)
  let some callee := s.resolve n | throw s!"unknown lexical callee '{n}'"
  return (callee,← s.typeArguments ts)

/-- The lexical target remains the provider. A scheduler must first
    activate ordinary code that forwards its complete frame and status. -/
def Forwarding (origin : String) (leaf worker : CheckedProc) : Prop :=
  leaf.decl.nativeLeaf.isSome ∧ worker.decl.origin = origin ∧ worker.decl.isPrivate ∧
  worker.decl.sourceName.startsWith "(joined " ∧
  worker.decl.nativeLeaf.isNone ∧ !worker.decl.isMethod ∧ worker.decl.locals.isEmpty ∧
  worker.decl.params = leaf.decl.params ∧ Link.SameFrame worker.decl leaf.decl ∧
  worker.code = #[.step (.call leaf.decl.name (leaf.decl.params.map Ty.var) (List.range leaf.decl.args.length) []) 1 2,
    .ret true, .ret false]

instance : Decidable (Forwarding origin leaf worker) := by unfold Forwarding; infer_instance

/-- Search by checked frame and instruction sequence. Never infer the
    worker's meaning from its generated symbol. -/
def providerArm (input : Checked) (origin : String) (leaf : CheckedProc) :
    Result {name // ∃ worker, input.findProc? name = some worker ∧ Forwarding origin leaf worker} := do
  let some q := input.procs.find? (fun w => decide (Forwarding origin leaf w))
    | throw s!"no worker forwards both exits of '{leaf.decl.name}'"
  match hit : input.findProc? q.decl.name with
  | some w =>
    if ok : Forwarding origin leaf w then return ⟨_,w,hit,ok⟩
    throw "ambiguous provider worker"
  | none => throw "missing provider worker"

def providerForwarder (input : Checked) (worker : CheckedProc) : Bool :=
  match (worker.code[0]? : Option Instr) with
  | some (.step (.call n ..) ..) => worker.decl.sourceName.startsWith "(joined " &&
      (input.findProc? n).any (fun leaf => decide (Forwarding worker.decl.origin leaf worker))
  | _ => false

private def appendResolved (d : Proc) (line : Core.Line) (target : String × List Ty) (args : List String) : Result Proc := do
  let (name,types) := target
  let content := Vive.Source.Instruction.ofWords ("call" :: name :: args)
  let binding := Vive.Source.Call.parse (args.takeWhile (!["->","else","?"].contains ·))
  let grants ← Vive.Std.Primitives.grantCut? d.imports binding.grants
  Syntax.appendCall d {line with content, resolvedCall := some types,grantCut := line.grantCut <|> grants} name args

private def appendCall (s : Source) (d : Proc) (line : Core.Line) (words : List String) : Result Proc := do
  let target :: args := words | throw "missing framed target"
  appendResolved d line (← s.invocation target) args

private def arm (s : Source) (input : Checked) (origin target : String) : Result (String × List Ty) := do
  let (n,ts) ← s.invocation target
  let leaf ← input.procedure n
  if leaf.decl.nativeLeaf.isNone then return (n,ts)
  return ((← providerArm input origin leaf).val,ts)

/-- The continuation of the right worker depends on the left outcome.
    A launch refusal has a fifth destination and calls neither worker. -/
private def parallel (s : Source) (input : Checked) (d : Proc) (line : Core.Line) (words : List String) : Result Proc := do
  let (left,rest) ← Vive.Source.splitClause "|" words
  let (right,exits) ← Vive.Source.splitClause "->" rest
  let [yy,yn,ny,nn,unstarted] := exits | throw "missing join outcomes"
  let l::xs := left | throw "missing left worker"
  let r::ys := right | throw "missing right worker"
  let (d,a) := Vive.Frontend.parallelInputs d [] xs line
  let (d,b) := Vive.Frontend.parallelInputs d xs ys line
  let left ← arm s input d.origin l
  let right ← arm s input d.origin r
  let start := d.body.size
  let worker := fun (i : Nat) => s!"(worker {start+i})"
  let labels := (List.range' 1 3).map fun i => (worker i,start+i)
  let gate := {line with content := ["parallel dispatch","->",worker 1,unstarted]}
  let d := {d with labels := labels ++ d.labels, body := d.body.push gate}
  let d ← appendResolved d line left (a ++ ["->",worker 2,worker 3])
  let d ← appendResolved d line right (b ++ ["->",yy,yn])
  appendResolved d line right (b ++ ["->",ny,nn])

private def appendLine (s : Source) (input : Checked) (d : Proc) (line : Vive.Source.Line) : Result Proc := do
  let line := Frontend.locatedLine d.origin line
  let line ← ByteFields.resolveLine s.byteFields (FieldProjection.recordReceiver d) line
  let (label,words) := Vive.Source.statement line.words
  let d := label.elim d fun n => {d with labels := (n,d.body.size) :: d.labels}
  let raw : Core.Line := {location := line.location,content := .text words}
  match words with
  | [] => return d
  | ["tabulate",size] =>
    let some count := size.toNat? | throw "invalid table extent"
    return {d with tabulate := some {width := none,count,sourceName := d.name,location := line.location}}
  | ["tabulate",storage,size] =>
    let width ← Core.tableWidth storage
    let some count := size.toNat? | throw "invalid table extent"
    return {d with tabulate := some {width,count,sourceName := d.name,location := line.location}}
  | "match" :: value :: arms => Syntax.Variants.matchValue input.records d raw value arms
  | "parallel" :: arms => parallel s input d raw arms
  | "tail" :: args =>
    let yes := s!"(tail {d.body.size} ok)"
    let no := s!"(tail {d.body.size} err)"
    let d ← appendCall s d {raw with tailCall := true} (args ++ ["->",yes,no])
    return {d with labels := (yes,d.body.size) :: (no,d.body.size+1) :: d.labels,
                   body := d.body ++ #[{raw with content := ["return","ok"]},{raw with content := ["return","err"]}]}
  | "split.call" :: target :: args | "ranges.call" :: target :: args | "edit.call" :: target :: args =>
    let (name,types) ← s.invocation target
    let line := {raw with content := .text (words.head! :: name :: args),resolvedCall := some types}
    return {d with body := d.body.push line}
  | "call" :: args => appendCall s d raw args
  | "call.isolated" :: args => appendCall s d {raw with isolatedCall := true} args
  | op :: args =>
    if (Vive.Source.LayoutQuery.fromOp? op).isSome then
      let _ :: spelling :: _ := args | throw "missing layout type"
      let types ← s.typeArguments [s.types.resolve spelling]
      return {d with body := d.body.push {raw with resolvedCall := some types}}
    if op.startsWith "call.permit[" then
      let limit ← Syntax.callLimit d op (args.drop 1)
      appendCall s d {raw with effectLimit := some limit} args
    else return {d with body := d.body.push raw}

private def markAt (start : Bool) (i : Nat) := s!"(expression {start} {i})"

structure WordUse where
  operator : String
  wrapping : Bool
  left : Arg
  right : Arg
  result : Nat
  start : Nat
  stop : Nat
  refusal : Option Nat
  framed : Bool := true
  deriving Inhabited

structure ReadUse where
  place : Nat
  saved : Nat
  start : Nat
  stop : Nat
  deriving Inhabited

abbrev Route := Surface.Frame.BooleanContext Nat

private def route (lookup : String → Result Nat) : Surface.Frame.BooleanContext String → Result Route
  | .result a b => do return .result (← lookup a) (← lookup b)
  | .negate outer => do return .negate (← route lookup outer)
  | .both rhs outer => do return .both (← lookup rhs) (← route lookup outer)
  | .either rhs outer => do return .either (← lookup rhs) (← route lookup outer)

/-- Lexical short circuit. An unneeded operand is skipped. -/
def destination : Route → Bool → Nat
  | .result yes no, value => if value then yes else no
  | .negate outer, value => destination outer (!value)
  | .both rhs outer, value => if value then rhs else destination outer false
  | .either rhs outer, value => if value then destination outer true else rhs

structure Predicate where
  operator : String
  negate : Bool
  left : Arg
  right : Arg
  site : Nat
  alternatives : Route
  destination : Option Nat
  deriving Inhabited

private def commands (s : Source) (input : Checked) (name origin : String) (locals : Array String)
    (lines : Array Vive.Source.Line) (o : Surface.Frame.Observed)
    (matchGuards : Std.HashMap Nat (Array Vive.Source.Line)) : Result Proc := do
  let ports ← s.ports
  let args := ports.map fun a => ({name := a.name,ty := a.ty,live := a.entry,origins := a.roots,brand := a.brand} : Slot)
  let locals ← locals.toList.mapM fun x => do
    let [n,t] := x.splitOn ":" | throw s!"untyped local '{x}'"
    s.slot (if n.endsWith "?" then n.dropRight 1 else n) t false
  let names := fun (test : Port → Bool) => (ports.filter test).map (·.name)
  let d : Proc := {
    name,origin,location := origin,params := s.params.drop s.inst.length,args,locals,yes := names (·.yes),no := names (·.no)
    imports := s.imports,capabilities := ← Frontend.parseCapabilities s.imports s.signature
    deadlockFree := s.deadlockFree
    labels := [],body := #[],valueInputs := names (·.value),requiredReadOnly := s.signature.requiredReadOnly}
  let expanded ← s.expand origin lines
  let lines := expanded.body
  let starts := Std.HashSet.ofArray (o.calculations.map (·.start) ++
    o.reads.map (·.start) ++ o.reads.map (·.stop) ++ o.predicates.map (·.site))
  let stops := Std.HashSet.ofArray (o.calculations.map (·.stop))
  let mut d := {d with issuedIn := expanded.issuedIn origin}
  for i in [:lines.size+1] do
    if stops.contains i then d := {d with labels := (markAt false i,d.body.size) :: d.labels}
    if let some guards := matchGuards[i]? then d ← guards.foldlM (appendLine s input) d
    if starts.contains i then d := {d with labels := (markAt true i,d.body.size) :: d.labels}
    if let some line := lines[i]? then d ← appendLine s input d line
  return ← ValueInputs.expand d

/-- Named continuations express fallthrough, refusal or a jump to a label.
    The action has resolved operands, but has no physical successor PC. -/
inductive Statement where
  | halt (ok : Bool)
  | fault
  | jump (label : String)
  | effect (op : Op) (edge : Check.Continuation)
  deriving Inhabited

structure Script where
  frame : Proc
  forms : Array Statement
  products : Check.PlaceOperands.Plan
  scope : ProcedureScope
  calculations : List WordUse
  reads : List ReadUse := []
  loans : List ReadUse := []
  predicates : List Predicate := []
  counts : List Surface.Frame.CountLoop := []
  literals : Std.HashMap String Vive.Source.Declaration := {}

private def statement (p : Program) (scope : Check.OperandScope) (line : Core.Line)
    (call : Option (Op × Check.Continuation)) : Result Statement := do
  if let some (op,edge) := call then return .effect op edge
  match line.words with
  | ["return","ok"] => return .halt true
  | ["return","err"] => return .halt false
  | ["fault"] => return .fault
  | ["jump",dest] => return .jump dest
  | ["branch",yes,no] => return .effect .choice (.branch yes no)
  | row =>
    let (words,suffix) := row.span (fun s => !["->","else","?"].contains s)
    let labels := Std.HashMap.ofList [("exit",0)]
    let .step op .. ← Check.resolveLine p scope labels 1 0 {line with content := .text (words ++ ["->","exit","exit"])} none
      | throw "expected primitive"
    return .effect op (← Check.Continuation.parse suffix)

/-- Interpret the labelled body of a provider using the declared procedures,
    records and methods visible at its binding site. -/
def scriptOf (p : Program) (methods : MethodTable) (d : Proc) (origin : String)
    (uses : Array Surface.Frame.Calculation := #[]) (reads : Array Surface.Frame.ScalarRead := #[])
    (predicates : Array Surface.Frame.Predicate := #[]) (counts : Array Surface.Frame.CountLoop := #[])
    (literals : Std.HashMap String Vive.Source.Declaration := {}) : Result Script := do
  let procs := p.procs
  -- Archived package members carry stable private names assigned by
  -- ProcedureScope.bind. Their local callers can use the original name.
  let locals := procs.filterMap fun q =>
    let suffix := "@" ++ q.origin
    if q.isPrivate && q.name.endsWith suffix then
      some ((q.origin,q.name.dropRight suffix.length),q)
    else none
  let scope : ProcedureScope := {procs,locals := Std.HashMap.ofList locals,publics := Std.HashMap.ofList (procs.map fun q => (q.name,q))}
  let prepared ← Check.Elaboration.prepare p scope methods d {}
  let d := prepared.decl
  let operands := Check.OperandScope.ofProc (ValueInputs.bodyScope d)
  let forms ← d.body.zipIdx.mapM fun (line,pc) => statement p operands line (prepared.callAt pc)
  let d := {d with args := d.args.map (Slot.resolveUses p.records), locals := d.locals.map (Slot.resolveUses p.records)}
  -- The source refusal continuation is an ordinary return, shared with
  -- the first explicit refusal when present.
  let (d,forms) := if forms.any (· matches .effect _ .propagate) && !forms.any (· matches .halt false) then
      ({d with body := d.body.push {location := origin,content := ["return","err"]}},forms.push (.halt false))
    else (d,forms)
  let labels := Std.HashMap.ofList d.labels
  let propagated := forms.findIdx? (· matches .halt false)
  let pc := fun n => (labels[n]?).elim (throw s!"missing source label '{n}'") pure
  let reads ← reads.toList.mapM fun r => do
    return (⟨← operands.index r.place,← operands.index r.saved,
      ← pc (markAt true r.start),← pc (markAt true r.stop)⟩ : ReadUse)
  let predicates ← predicates.toList.mapM fun t => do
    let pos ← pc (markAt true t.site)
    let (alternatives,destination) ← match t.alternatives with
      | .condition c => do pure (← route pc c,none)
      | .branch accept reject => do
        let yes ← accept.elim (pure (pos+1)) pc
        let no ← reject.elim (propagated.elim (throw "missing guard refusal") pure) pc
        pure (.result yes no,none)
      | .select dst l r => do pure (.result l r,some (← operands.index dst))
    return (⟨t.operator,t.negate,← operands.word t.left,← operands.word t.right,pos,alternatives,destination⟩ : Predicate)
  let calculations ← uses.toList.mapM fun u => do
    let some start := labels[markAt true u.start]? | throw "missing start of source operator"
    let some stop := labels[markAt false u.stop]? | throw "missing end of source operator"
    let refusal := u.refusal.elim propagated fun label => labels[label]?
    return (⟨u.operator,u.wrapping,← operands.word u.left,← operands.word u.right,
      ← operands.index u.result,start,stop,refusal,u.framed⟩ : WordUse)
  let d := {d with labels := d.labels.filter fun (label,_) => !label.startsWith "(expression "}
  return {frame := d,forms,products := prepared.places,scope,calculations,reads,predicates,counts := counts.toList,literals}

def scriptFrom (s : Source) (input : Checked) (name origin : String) (locals : Array String)
    (lines : Array Vive.Source.Line) (uses : Array Surface.Frame.Calculation := #[])
    (matchGuards : Std.HashMap Nat (Array Vive.Source.Line) := {})
    (reads : Array Surface.Frame.ScalarRead := #[]) (predicates : Array Surface.Frame.Predicate := #[])
    (counts : Array Surface.Frame.CountLoop := #[]) : Result Script := do
  let read := fun source => commands source input name origin locals lines
    {calculations := uses,reads,predicates} matchGuards
  let d ← match s.slice? with
    | none => read s
    | some p => do
      let body ← p.original?.mapM fun _ => read {s with inst := [],slice? := none}
      p.expand s.inst name body
  let procs := input.procs.map (·.decl)
  let p : Program := {records := input.records,procs}
  scriptOf p input.methods d origin uses reads predicates counts s.literals

/-- Elaborate tokens in the defining lexical environment. No checked body,
    PC, slot index or instruction is an input to the source reader. -/
def Source.elaborate (s : Source) (origin : String) : Result Surface.Frame.State := do
  let e := s.environment
  let (decl,sig) := s.enclosing.getD (s.declaration,s.signature)
  Surface.Frame.elaborate origin (some origin) (s.types.declaration decl) s.body.tokens s.body.logical
    e.shapes e.calls (sig.formals.filter (·.brand.isSome)) s.defaults e.tables (observe := true) (codes := e.codes) (members := s.body.members)

private def observed (s : Source) (st : Surface.Frame.State) : Result Surface.Frame.ObservedBody := do
  let some o := st.observed | throw "missing lexical observations"
  if s.enclosing.isNone then return ⟨st.locals,st.lines,st.matchGuards,o.toObserved⟩
  let name := s.declaration.procedure.get!.name
  if let some inner := o.workers[name]? then return inner
  -- An environment adapter is generated alongside the lifted body.
  -- It moves fields and calls that body, without source expressions.
  let some adapter := st.helpers.find? (fun d => d.procedure.any (·.name == name))
    | throw s!"missing closure worker '{name}'"
  let (locals,lines) := match adapter.body[0]?.map (·.words) with
    | some ("locals" :: locals) => (locals.toArray,adapter.body.extract 1 adapter.body.size)
    | _ => (#[],adapter.body)
  return ⟨locals,lines,{},{}⟩

/-- A provider operation unit carries the authored site of each labelled
    command. Preserve those sites from the header through both exits. -/
def operation (u : Surface.Operations.Unit) (path : String) : Result Vive.Source.Declaration := do
  let lines := u.lines.map fun l =>
    ({file := some path,number := l.origin.line,column := l.origin.column
      content := .ofWords (Vive.Source.lineTokens l.text.toSubstring)} : Vive.Source.Line)
  let d : Vive.Source.Declaration := {
    header := lines[0]!,body := lines.extract 1 (lines.size - 1),sourceName? := some u.name.text}
  return {d with procedure := some (← d.parseProcedure)}

def Source.resolveCounts (s : Source) (counts : Array Surface.Frame.CountLoop) : Result (Array Surface.Frame.CountLoop) :=
  counts.mapM fun loop => do
    let some (offsets,payload) := loop.tables | return loop
    let tables := ((← s.invocation offsets).1,(← s.invocation payload).1)
    return {loop with tables := some tables}

def readScript (s : Source) (input : Checked) (name origin : String) : Result Script := do
  if let some u := s.operation? then
    let d ← operation u origin
    let (locals,lines) := match d.body[0]?.map (·.words) with
      | some ("locals" :: locals) => (locals.toArray,d.body.extract 1 d.body.size)
      | _ => (#[],d.body)
    return ← scriptFrom s input name origin locals lines
  if s.slice?.any (·.original?.isNone) then return ← scriptFrom s input name origin #[] #[]
  let body ← observed s (← s.elaborate origin)
  let o := body.expressions
  scriptFrom s input name origin body.locals body.lines o.calculations body.matchGuards o.reads o.predicates
    (← s.resolveCounts o.counts)

def Script.next (s : Script) (i : Nat) (ok : Bool) (edge : Check.Continuation) : Option Nat :=
  match edge with
  | .next => some (i+1)
  | .propagate => if ok then some (i+1) else s.forms.findIdx? (· matches .halt false)
  | .otherwise label => if ok then some (i+1) else s.frame.labels.lookup label
  | .target label => s.frame.labels.lookup label
  | .branch yes no => s.frame.labels.lookup (if ok then yes else no)

def Script.fetch (s : Script) (i : Nat) : Option Instr := do
  match ← s.forms[i]? with
  | .halt ok => return .ret ok
  | .fault => return .fault
  | .jump dest => return .jump (← s.frame.labels.lookup dest)
  | .effect op edge => return .step op (← s.next i true edge) (← s.next i false edge)

def Script.raw (s : Script) : Package.Body :=
  {decl := s.frame, code := (Array.range s.forms.size).map fun i => (s.fetch i).getD .fault
   unwind := #[], occupied := #[], forgets := []}

private def Script.actionFrom (s : Script) (ctx : Selection.Context) (raw : Package.Body) (i : Nat) :=
  (s.fetch i).bind (ctx.expansion ⟨s.frame.name,[]⟩ raw i)

/-- Resolve calls and structural key operations in the source frame.
    Semantic successors of an action follow its ordered assignments. -/
def Script.action (s : Script) (ctx : Selection.Context) : Nat → Option Selection.Action :=
  s.actionFrom ctx s.raw

private def returns : Instr → Option Bool
  | .ret ok => some ok
  | _ => none

private def exit_ : Statement → Option Bool
  | .halt ok => some ok
  | _ => none

structure Schedule (s : Script) (c : Selection.Context) (graph : Checked) where
  code : Array Instr
  selected : ∀ i ∈ List.range s.forms.size, Selection.Implements code i (s.action c i) (Alignment.refusal graph graph)
  exits : ∀ i ∈ List.range code.size, (code[i]?).bind returns = (s.forms[i]?).bind exit_

def Script.schedule (s : Script) (c : Selection.Context) (graph : Checked) : Result (Schedule s c graph) := do
  let action := s.actionFrom c s.raw
  let ops ← (Array.range s.forms.size).mapM fun i => do
    if let some a := action i then return a
    -- Check that the placeholder is unreachable once the callees are resolved.
    if s.fetch i matches some (.step (.call ..) ..) then return ⟨[],.fault⟩
    throw s!"unresolved source action {i}"
  let code := Selection.assemble ops
  if same : (∀ i ∈ List.range s.forms.size, Selection.Implements code i (action i) (Alignment.refusal graph graph)) ∧
      ∀ i ∈ List.range code.size, (code[i]?).bind returns = (s.forms[i]?).bind exit_ then
    return ⟨code,same.1,same.2⟩
  else throw "selected calls, prelude or exits differ from authored commands"

theorem Schedule.action (l : Schedule s c graph) (bound : i < s.forms.size)
    (live : Alignment.Live l.code i (Alignment.refusal graph graph)) :
    ∃ ins a, s.fetch i = some ins ∧ c.expansion ⟨s.frame.name,[]⟩ s.raw i ins = some a ∧
      Selection.Sequence l.code i a.last a.pre := by
  have selected := l.selected i (List.mem_range.mpr bound)
  obtain ⟨a,chosen,steps⟩ := selected.visited live
  obtain ⟨ins,site,args⟩ := Option.bind_eq_some.mp chosen
  exact ⟨ins,a,site,args,steps⟩

theorem Schedule.call {i : Nat} (l : Schedule s c graph)
    (site : s.forms[i]? = some (.effect (.call n ts args ws) edge))
    (live : Alignment.Live l.code i (Alignment.refusal graph graph)) :
    ∃ inst symbol yes no, s.next i true edge = some yes ∧ s.next i false edge = some no ∧
      Selection.choose c.source.bindings (.ofCall n ts []) = some inst ∧
      c.linked.selectMethod (.ofCall n ts []) = .ok inst ∧ Selection.instanceOf c.named symbol = some inst ∧
      l.code[i]? = some (.step (.call symbol [] args ws) yes no) := by
  obtain ⟨_,_,fetch,expand,executed⟩ := l.action (Array.getElem?_eq_some_iff.mp site).1 live
  obtain ⟨form,found,fetch⟩ := Option.bind_eq_some.mp fetch
  cases Option.some.inj (site.symm.trans found)
  obtain ⟨yes,left,more⟩ := Option.bind_eq_some.mp fetch
  obtain ⟨no,right,last⟩ := Option.bind_eq_some.mp more
  cases Option.some.inj last
  simp only [Selection.Context.expansion,Selection.action,Selection.plan,Selection.instruction,Script.raw,
    List.zip_nil_right,Option.map_eq_some'] at expand
  obtain ⟨_,⟨sym,picked,rfl⟩,rfl⟩ := expand
  obtain ⟨inst,chosen,matches_,_,same⟩ := Selection.target_selected picked
  exact ⟨inst,sym,yes,no,left,right,chosen,matches_,same,executed⟩

theorem Schedule.halt {i : Nat} (l : Schedule s c graph) (hit : l.code[i]? = some (.ret ok)) :
    s.forms[i]? = some (.halt ok) := by
  have eq := l.exits i (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hit).1)
  simp only [hit,Option.bind_some,returns] at eq
  obtain ⟨form,read,end_⟩ := Option.bind_eq_some.mp eq.symm
  cases form <;> simp [exit_] at end_
  simpa [end_] using read

/-- The physical placement pass proposes an implementation. The ordered
    source proof checks moves and operand reads against the earlier schedule. -/
def Script.interpret (s : Script) (c : Selection.Context) (graph : Checked) : Result CheckedProc := do
  let input := c.linked
  let (d,code) := Check.PlaceOperands.lower s.products s.scope s.frame s.raw.code
  let without := Std.HashSet.ofList (input.procs.filterMap fun q =>
    if q.decl.linkageOrigin.isNone && q.decl.withoutRefusal q.code then some q.decl.name else none)
  let (d,code) := Check.LoanLiveness.elaborate s.scope.publics without d code
  let raw := {s.raw with decl := d,code}
  let inst := ProcInstance.mk d.name []
  let ops ← code.zipIdx.mapM fun (ins,pc) =>
    Selection.materialize code pc (c.expansion inst raw pc ins)
  let rows := Selection.layout ops
  let d := c.frame inst d.name raw none rows
  -- Use the lexical identity from the original instance in diagnostics
  -- from the reconstructed body. Its executable symbol stays specialized.
  let original := (Selection.instanceOf c.named d.name).bind fun i => c.source.definition i.name
  let d := {d with sourceName := (original.map (·.decl.sourceName)).getD d.sourceName}
  unless d.locals.all (fun slot => decide (Selection.Stored c.pool slot)) do throw "missing source byte literal"
  return CheckedProc.ofCode d (rows.map Prod.snd) (calls := SSA.signatures (graph.procs.map (·.decl)))

end Vive.Compiler.Correspondence.Frame
