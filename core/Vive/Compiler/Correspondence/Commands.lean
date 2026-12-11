-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Frame
import Vive.Compiler.Correspondence.Script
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

private def route (lookup : String → Result Nat) : Surface.Frame.BooleanContext String → Result Route
  | .result a b => do return .result (← lookup a) (← lookup b)
  | .negate outer => do return .negate (← route lookup outer)
  | .both rhs outer => do return .both (← lookup rhs) (← route lookup outer)
  | .either rhs outer => do return .either (← lookup rhs) (← route lookup outer)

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

end Vive.Compiler.Correspondence.Frame
