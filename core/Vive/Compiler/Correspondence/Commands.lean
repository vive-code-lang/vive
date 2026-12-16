-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Frame.Contract
import Vive.Compiler.Correspondence.Link.Frame
import Vive.Compiler.Correspondence.Script
import Vive.Core.Check.Bodies
import Vive.Core.Check.Resolve
import Vive.Compiler.Correspondence.Frame.Bindings
import Vive.Frontend.Body
import Vive.Frontend.Inputs

/-! Read the same lexical places and arguments as the framed parser.
    Continuations remain symbolic until a separate translation check. -/
namespace Vive.Compiler.Correspondence.Frame
open Core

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
  let binding := Vive.Source.Call.parse (args.takeWhile Vive.Source.Call.argument)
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

/-- The right worker has distinct continuations for the two outcomes
    of the left. A launch refusal goes directly to the fifth label. -/
private structure Join where
  left : String
  leftArgs : List String
  right : String
  rightArgs : List String
  yes : Check.Continuation
  no : Check.Continuation
  unstarted : String

private def Join.read (words : List String) : Result Join := do
  let (left,rest) ← Vive.Source.splitClause "|" words
  let (right,exits) ← Vive.Source.splitClause "->" rest
  let [yy,yn,ny,nn,unstarted] := exits | throw "missing join outcomes"
  let l::xs := left | throw "missing left worker"
  let r::ys := right | throw "missing right worker"
  return ⟨l,xs,r,ys,.branch yy yn,.branch ny nn,unstarted⟩

private def parallel (s : Source) (input : Checked) (d : Proc) (line : Core.Line) (j : Join) : Result Proc := do
  let (d,a) := Vive.Frontend.parallelInputs d [] j.leftArgs line
  let (d,b) := Vive.Frontend.parallelInputs d j.leftArgs j.rightArgs line
  let left ← arm s input d.origin j.left
  let right ← arm s input d.origin j.right
  let start := d.body.size
  let worker := fun (i : Nat) => s!"(worker {start+i})"
  let labels := (List.range' 1 3).map fun i => (worker i,start+i)
  let gate := {line with content := ["parallel dispatch","->",worker 1,if line.totalFork then worker 1 else j.unstarted]}
  -- A joined arm asserts a share of the derived allocation. Only an
  -- ordinary call installs a new grant cut at the worker instruction.
  let call := fun (t : String × List Ty) args edge =>
    {line with content := .invoke ⟨t.1,Vive.Frontend.Body.parallelCut line.totalFork args,edge⟩, resolvedCall := some t.2}
  let body := d.body ++ #[gate, call left a (.branch (worker 2) (worker 3)),
    call right b j.yes, call right b j.no]
  return {d with labels := labels ++ d.labels, body}

private def emit (d : Proc) (line : Core.Line) : Proc :=
  {d with body := d.body.push line}

private def appendStatement (s : Source) (input : Checked) (d : Proc) (location : String)
    (words : List String) (priorities : List (List Nat)) : Result Proc := do
  let op :: args := words | return d
  let raw : Core.Line := {location,content := .text words,priorities}
  match op with
  | "int.set" =>
    let dst :: src :: edge := args | return emit d raw
    if s.inst.isEmpty || !src.contains '.' then return emit d raw
    let n := src.takeWhile (· != '.')
    let some ty := (s.params.zip s.inst).lookup n | return emit d raw
    let scope := Check.OperandScope.ofProc d
    let some upper := Check.integerEndpoint? scope .set (.var n) [src] | return emit d raw
    discard <| scope.typed dst ty
    let domain ← Check.integerDomain ty
    let value := if upper then domain.hi else domain.lo
    return emit d {raw with content := .text (op :: dst :: toString value :: edge)}
  | "tabulate" =>
    let (width,size) ← match args with
      | [size] => pure (none,size)
      | [storage,size] => do pure (some (← Core.tableWidth storage),size)
      | _ => return emit d raw
    let some count := size.toNat? | throw "invalid table extent"
    return {d with tabulate := some {width,count,sourceName := d.sourceName,location}}
  | "return" =>
    let dst :: arm :: fields := args | return emit d raw
    let d := emit d {raw with content := .text (["inject",dst,SourceSlots.operandName arm] ++ fields)}
    return emit d {raw with content := .text ["return","ok"]}
  | "match" =>
    if let "call" :: n :: rest := args then
      let (target,types) ← s.invocation n
      return emit d {raw with content := .text ("match call" :: target :: rest), resolvedCall := some types}
    let value :: arms := args | return emit d raw
    Syntax.Variants.matchValue input.records d raw (Syntax.Variants.matchSlot value) arms
  | "dispatch" | "taildispatch" =>
    let content ← Source.Targets.mapInstruction raw.content fun n =>
      (s.resolve n).elim (throw s!"unknown dispatch target '{n}'") pure
    return emit d {raw with content,resolvedCall := some []}
  | "parallel" => parallel s input d raw (← Join.read args)
  | "fork" =>
    let left :: right :: more := args | throw "fork needs two workers"
    let (words,exits) ← Vive.Source.splitClause "->" more
    let [yes,no] := exits | throw "missing fork outcomes"
    let binding := Vive.Source.Call.parse (Vive.Source.Call.given words)
    let selected := binding.operands.getD []
    let remaining := (d.args.map (·.name)).filter (!selected.contains ·)
    let cut ← Vive.Std.Primitives.grantCut? d.imports binding.grants
    parallel s input d {raw with grantCut := cut,totalFork := true}
      ⟨left,selected,right,remaining,.branch yes no,.branch no no,no⟩
  | "tail" =>
    let yes := s!"(tail {d.body.size} ok)"
    let no := s!"(tail {d.body.size} err)"
    let d ← appendCall s d {raw with tailCall := true} (args ++ ["->",yes,no])
    return {d with labels := (yes,d.body.size) :: (no,d.body.size+1) :: d.labels,
                   body := d.body ++ #[{raw with content := ["return","ok"]},{raw with content := ["return","err"]}]}
  | "call" => appendCall s d raw args
  | "call.isolated" => appendCall s d {raw with isolatedCall := true} args
  | _ =>
    if Source.Targets.storageHandler op then
      let target :: actuals := args | return emit d raw
      let (name,types) ← s.invocation target
      let grants := (raw.content.before actuals).filter (Vive.Source.hasMarker · '@')
      let cut ← Vive.Std.Primitives.grantCut? d.imports grants
      return emit d {raw with content := .text (op :: name :: actuals),resolvedCall := some types,grantCut := cut}
    if (Vive.Source.LayoutQuery.fromOp? op).isSome then
      let dst :: spelling :: edge := args | throw "missing layout type"
      let types ← s.typeArguments [s.types.resolve (SourceSlots.operandLabel spelling)]
      return emit d (Frontend.layoutLine raw op dst spelling edge types)
    if op.startsWith "call.permit[" then
      let limit ← Syntax.callLimit d op (args.drop 1)
      appendCall s d {raw with effectLimit := some limit} args
    else return emit d raw

private def appendLine (s : Source) (input : Checked) (bound : String → Bool)
    (priorities : List (List Nat)) (d : Proc) (line : Vive.Source.Line) : Result Proc := do
  let line := Frontend.locatedLine d.origin line
  let line ← ByteFields.resolveLine s.byteFields bound line
  let (label,words) := Vive.Source.statement line.words
  let d := label.elim d fun n => {d with labels := (n,d.body.size) :: d.labels}
  appendStatement s input d line.location words priorities

private def markAt (start : Bool) (i : Nat) := s!"(expression {start} {i})"

private def isExpression (label : String) := label.startsWith "(expression "

/-- Coverage gives names to positions and implicit continuations. Only
    control labels can require clearing a discarded result for reentry. -/
private def controlLabel (name : String) :=
  !isExpression name && !name.startsWith "(position " && name != "(ordinary refusal)"

private def commands (s : Source) (input : Checked) (name origin : String) (locals : Array String)
    (lines : Array Vive.Source.Line) (o : Surface.Frame.Observed)
    (matchGuards : Std.HashMap Nat (Array Vive.Source.Line)) : Result Proc := do
  let ports ← (s.specialize []).ports
  let args := ports.map fun a => ({name := a.name,ty := a.ty,live := a.entry,origins := a.roots,brand := a.brand} : Slot)
  -- The body readers already resolved local types, including private
  -- names returned by imports. Only type parameters still need substitution.
  let scope ← s.typeScope
  let locals ← (Vive.Source.sharedTypes locals.toList).mapM fun x => do
    let [n,t] := Vive.Source.splitFields x ':' | throw s!"untyped local '{x}'"
    let slot ← Frontend.Header.slotType scope.resolve s.params origin (if n.endsWith "?" then n.dropRight 1 else n) t false
    return {slot with location := none}
  let names := fun (test : Port → Bool) => (ports.filter test).map (·.name)
  let d : Proc := {
    name,origin,location := origin,params := s.params,args,locals,yes := names (·.yes),no := names (·.no)
    imports := s.imports,capabilities := ← Frontend.parseCapabilities s.imports s.signature
    deadlockFree := s.deadlockFree
    labels := [],body := #[],valueInputs := names (·.value),requiredReadOnly := s.signature.requiredReadOnly}
  let labels := if s.layouts.modules.isEmpty then [] else locals.filterMap fun f =>
    (SourceSlots.operandLabel? f.name).map fun label => (f.name,label)
  let source := if labels.isEmpty then s else {s with declaration.sourceSlots := labels ++ s.declaration.sourceSlots}
  let expanded ← source.expand origin lines
  let lines := expanded.body
  let starts := Std.HashSet.ofArray (o.calculations.map (·.start) ++
    o.reads.map (·.start) ++ o.reads.map (·.stop) ++ o.predicates.map (·.site))
  let stops := Std.HashSet.ofArray (o.calculations.map (·.stop))
  -- Byte layout names bind in the written frame. A type argument can
  -- introduce a record field of the same name only after this choice.
  let d := {d with issuedIn := expanded.issuedIn origin}
  let bound := (FieldProjection.extentIndex d).val input.records d
  let mut d := if s.inst.isEmpty then d else
    {(Selection.decl d ⟨name,s.inst⟩ name) with params := s.params.drop s.inst.length}
  let mut priority := []
  for i in [:lines.size+1] do
    if stops.contains i then d := {d with labels := (markAt false i,d.body.size) :: d.labels}
    if let some guards := matchGuards[i]? then d ← guards.foldlM (appendLine s input bound []) d
    if starts.contains i then d := {d with labels := (markAt true i,d.body.size) :: d.labels}
    if let some line := lines[i]? then
      if let .text ("unwind" :: names) := line.content then
        let (fields?,groups) ← Frontend.Body.order d names
        d := {d with priorityFields? := fields?}
        priority := groups
      else
        d ← appendLine s input bound priority d line
        priority := []
  return ← ValueInputs.expand d

private def control? : List String → Option Statement
  | ["return","ok"] => some (.halt true)
  | ["return","err"] => some (.halt false)
  | ["fault"] => some .fault
  | ["jump",dest] => some (.jump dest)
  | ["branch",yes,no] => some (.effect .choice (.branch yes no))
  | _ => none

private def statement (p : Program) (scope : Check.OperandScope) (line : Core.Line)
    (call : Option (Op × Check.Continuation)) : Result Statement := do
  if let some (op,edge) := call then return .effect op edge
  let row := line.words
  if let some direct := control? row then return direct
  let (words,suffix) := row.span Vive.Source.Call.argument
  return .effect (← Check.resolvePrimitive p scope line words) (← Check.Continuation.parse suffix)

/-- Interpret the labelled body of a provider using the declared procedures,
    records and methods visible at its binding site. -/
def scriptOf (p : Program) (methods : MethodTable) (d : Proc) (origin : String)
    (o : Surface.Frame.Observed := {})
    (literals : Std.HashMap String Vive.Source.Declaration := {})
    (scope : ProcedureScope := archivedScope p.procs) (physical := false) : Result Script := do
  let prepare := if physical then Admission.withOperands p scope methods d pure
    else Check.Elaboration.prepareWithLabels p scope methods d {} (some controlLabel)
  let prepared ← prepare
  let d := prepared.decl
  let operands := Check.OperandScope.ofProc (ValueInputs.bodyScope d)
  let forms ← d.body.zipIdx.mapM fun (line,pc) => statement p operands line (prepared.callAt pc)
  let d := {d with args := d.args.map (Slot.resolveUses p.records), locals := d.locals.map (Slot.resolveUses p.records)}
  -- Keep propagation outside every operand lifetime in the lexical schedule.
  let (d,forms) := if forms.any (· matches .effect _ .propagate) && (refusalExit? forms).isNone then
      ({d with body := d.body.push {location := origin,content := ["return","err"]}},forms.push (.halt false))
    else (d,forms)
  let labels := Std.HashMap.ofList d.labels
  let propagated := refusalExit? forms
  let pc := fun n => (labels[n]?).elim (throw s!"missing source label '{n}'") pure
  let mut reads := []
  for r in o.reads do
    let place ← operands.index r.place
    let saved ← operands.index r.saved
    let first ← pc (markAt true r.start)
    -- An unchanged register must survive setup too. A snapshot begins
    -- at the copy itself, after the renewed field loans.
    let start := if place == saved then first else operationStart d first
    let u : ReadUse := ⟨place,saved,start,operationStart d (← pc (markAt true r.stop))⟩
    if first < start then reads := ⟨place,place,first,start⟩ :: reads
    if u.start != u.stop || u.place != u.saved then reads := u :: reads
  reads := reads.reverse
  let binary (site : Nat) (x y : String) (uses : List ReadUse) : Result (Nat × Arg × Arg × List ReadUse) := do
    let first ← pc (markAt true site)
    let pos := operationStart d first
    let left ← operands.word x
    let right ← operands.word y
    -- Check that both registers survive any intervening field bindings.
    let mut uses := uses
    if first < pos then
      for arg in [left,right] do
        if let .reg i := arg then uses := ⟨i,i,first,pos⟩ :: uses
    return (pos,left,right,uses)
  let mut predicates : Array Predicate := #[]
  for t in o.predicates do
    let (pos,left,right,held) ← binary t.site t.left t.right reads
    reads := held
    let (alternatives,destination) ← match t.alternatives with
      | .branch accept reject => do
        let yes ← accept.elim (pure (pos+1)) pc
        let no ← reject.elim (propagated.elim (throw "missing guard refusal") pure) pc
        pure (.result (.next yes) (.next no),none)
      | .select dst l r => do pure (.result (.word (← operands.word l)) (.word (← operands.word r)),some (← operands.index dst))
    predicates := predicates.push ⟨t.operator,t.negate,left,right,pos,alternatives,destination⟩
  let mut calculations : Array WordUse := #[]
  for u in o.calculations do
    let (start,left,right,held) ← binary u.start u.left u.right reads
    reads := held
    let stop ← pc (markAt false u.stop)
    let refusal := u.refusal.elim propagated fun label => labels[label]?
    calculations := calculations.push ⟨u.operator,u.wrapping,left,right,← operands.word u.result,start,stop,refusal⟩
  let d := {d with labels := d.labels.filter fun (label,_) => !isExpression label}
  return {frame := d,forms,products := prepared.places,scope,calculations := calculations.toList,reads,predicates := predicates.toList,counts := o.counts.toList,literals}

def scriptFrom (s : Source) (input : Checked) (name origin : String) (locals : Array String)
    (lines : Array Vive.Source.Line) (o : Surface.Frame.Observed)
    (matchGuards : Std.HashMap Nat (Array Vive.Source.Line) := {})
    (scope : LinkedScope input := ⟨_,rfl⟩) (physical := false) : Result Script := do
  let read := fun source => commands source input name origin locals lines o matchGuards
  let d ← match s.slice? with
    | none => read s
    | some p => do
      let body ← p.original?.mapM fun _ => read {s with inst := [],slice? := none}
      p.expand s.inst name body
  let scope := scope.val
  let p : Program := {records := input.records,procs := scope.procs}
  scriptOf p input.methods d origin o s.literals scope physical

end Vive.Compiler.Correspondence.Frame
