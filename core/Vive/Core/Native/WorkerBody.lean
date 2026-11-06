import Vive.Core.Native.LoopFma
import Vive.Core.Native.LoopMemory
import Vive.Core.Tabulate
import Vive.Core.CLayout.Types
import Vive.Core.Native.Emitter
import Vive.Core.Parallel.Site
import Vive.Core.Native.Instructions
import Vive.Core.Native.RecordValidation
import Vive.Core.Native.LinearByteFold
import Vive.Core.Native.WorkerPrototype
import Vive.Core.Native.WorkerSelection
import Vive.Core.Native.LoopOrdered
import Vive.Core.Native.LoopLanes
import Vive.Core.Native.StructuredLoop
import Vive.Core.Native.LoopAffine
import Vive.Core.Native.Scan
import Vive.Core.Native.ChannelLoop
import Vive.Core.Native.Target
import Vive.C.Statement
import Vive.Core.Native.ForeignWorker
import Vive.Core.Native.Assembly
import Vive.Core.BytePrefix
import Vive.Core.Check.CallAccess
import Vive.Core.StoredWordPlan
import Vive.Core.Optimize.CountedAccess
import Vive.Core.StripLoop
import Vive.Core.Optimize.ShiftRuns
import Vive.Core.Optimize.ByteMoveRuns
import Vive.Core.Optimize.BytePredicateRun
import Vive.Core.SlotUse.DiscardedDivResults
import Vive.Core.Optimize.CounterCycles
import Vive.Core.CallBounds.Plan
import Vive.Core.CursorBounds
import Vive.Core.Optimize.Compaction.Close
import Vive.Core.Optimize.Compaction.Vacancy

/-! Render planned workers as C functions, including their loops and tables. -/
open Vive.C (Statement)

namespace Vive.Core
namespace Native

open Instructions

private def Emitter.tabulation (e : Emitter) (tableWords : TableReader) : Result (List String) := do
  let some spec := e.proc.decl.tabulate | return []
  let words ← tableWords e.proc.decl.name spec
  let slot := e.place 0
  return ["  " ++ tableDeclaration words spec.width,
    "  if (" ++ slot ++ " < UINT64_C(" ++ toString spec.count ++ ")) { " ++ slot ++ " = table[" ++ slot ++ "]; return true; }"]

private def Emitter.stripStatement (e : Emitter) (index : String) : StripLoop.Statement → String
  | .set d a => e.place d ++ " = " ++ e.arg a ++ ";"
  | .bin f d a b => e.place d ++ " = " ++ binExpr e.layout.namePrefix f (e.arg a) (e.arg b) ++ ";"
  | .read d v layout => String.intercalate "\n" (["{"] ++
      readElement layout (e.place v ++ ".data + " ++ index) ++ [e.place d ++ " = value;", "}"])

private def Emitter.strip (e : Emitter) (loop : StripLoop.Loop e.proc) (fallback : Statement) : Statement :=
  let index := e.place loop.counter
  let stride := e.arg (.lit loop.stride)
  let guards := ["first <= last", "last <= UINT64_MAX - " ++ stride] ++ loop.views.map fun v =>
    let len := e.place v ++ ".len"
    len ++ " >= " ++ stride ++ " && last <= " ++ len ++ " - " ++ stride
  let operations := String.intercalate "\n" (loop.body.map (e.stripStatement index))
  let fast := Statement.join "\n" ["{",
    "const uint64_t first = " ++ index ++ ", last = " ++ e.place loop.limit ++ ";",
    "if (" ++ String.intercalate " && " guards ++ ") {",
    "const uint64_t trips = (last - first) / " ++ stride ++ " + 1;",
    "for (uint64_t j = 0; j < trips; ++j) {", index ++ " = first + j * " ++ stride ++ ";",
    operations, "}", index ++ " = first + trips * " ++ stride ++ ";",
    go loop.finish, "}", "}", .mark (label loop.header ++ "_scalar")]
  fast ++ "\n" ++ fallback

/-- A certified sequential scan can use a snapshot move only in the matching
    direction and only when every source and destination access will succeed.
    Other cases execute the original CFG, including its partial refusal state. -/
private def Emitter.countShifts (e : Emitter) (loop : ShiftRuns.Loop p head) : Statement :=
  let word := e.place loop.word
  let acc := e.place loop.accumulator
  let step := e.arg (.lit loop.increment)
  let count := "(UINT64_C(64) - vv_clz64(" ++ word ++ "))"
  "if (" ++ word ++ " != 0) { " ++ acc ++ " += " ++ count ++ " * " ++ step ++ "; " ++
    word ++ " = 0; } " ++ go loop.finish

private def Emitter.byteMove (e : Emitter) (scan : ByteMoveRuns.Loop p head) (scalar : Statement) : Statement := Id.run do
  let view := e.place scan.data
  let src := e.place scan.src
  let dst := e.place scan.dst
  let left := e.place scan.left
  let value := e.place scan.value
  let (guards, firstSrc, firstDst, lastRead, change) := match scan.direction with
    | .forward =>
      ([s!"{dst} <= {src}", s!"{src} <= {view}.len", s!"{left} <= {view}.len - {src}"],
        src, dst, s!"{src} + {left} - 1", "+=")
    | .backward =>
      ([s!"{src} <= {dst}", s!"{dst} <= {view}.len", s!"{left} <= {src}"],
        s!"({src} - {left})", s!"({dst} - {left})", s!"{src} - {left}", "-=")
  let checks := String.intercalate " && " (s!"{left} != 0" :: guards)
  let work : List Statement := [s!"{value} = {view}.data[{lastRead}];",
    s!"memmove({view}.data + {firstDst}, {view}.data + {firstSrc}, (size_t){left});",
    s!"{src} {change} {left};", s!"{dst} {change} {left};", s!"{left} = 0;", go scan.finish]
  return "if (" ++ checks ++ ") { " ++ Statement.join " " work ++ " } " ++ scalar

private def countedLabel (head pc : Nat) := label pc ++ "_bounded_" ++ toString head
private def countedScalar (head : Nat) := label head ++ "_bounded_scalar"

private def Emitter.countedGate (e : Emitter) (loop : CountedAccess.Loop e.proc e.storedWords)
    (scalar : Statement) : Statement := Id.run do
  let count := "(" ++ e.arg loop.bound ++ " - " ++ e.place loop.control ++ ")"
  let active := e.place loop.control ++ " < " ++ e.arg loop.bound
  let checks := ((loop.fields.map (·.need)).eraseDups).flatMap fun need =>
    match need with
    | .extent view bytes => [e.place view ++ ".len >= UINT64_C(" ++ toString bytes ++ ")"]
    | .cursor view index stride =>
      let len := e.place view ++ ".len"
      let base := e.place index
      [base ++ " <= " ++ len, count ++ " <= (" ++ len ++ " - " ++ base ++ ") / UINT64_C(" ++ toString stride ++ ")"]
  let rows := loop.rows.toList.flatMap fun plan => plan.needs.map fun need =>
    let cap := match need.capacity with
      | .bytes view => e.place view ++ ".len"
      | .word arg => e.arg arg
    s!"{e.arg loop.bound} <= {cap} / UINT64_C({need.stride})"
  return "if (" ++ String.intercalate " && " (active :: (checks ++ rows)) ++ ") " ++
    Statement.jump (countedLabel loop.head loop.head) ++ "\n" ++ Statement.mark (countedScalar loop.head) ++ " " ++ scalar

private def Emitter.countedBody (e : Emitter) (plans : List (List Nat))
    (mode : Optimizer.Body)
    (redirect : Nat → Statement → Statement)
    (loop : CountedAccess.Loop e.proc e.storedWords) : Result Statement := do
  let fast := countedLabel loop.head
  let test := "if (" ++ e.place loop.control ++ " < " ++ e.arg loop.bound ++ ") " ++
    Statement.jump (fast loop.first) ++ " " ++ go loop.exit
  let reads := Std.HashSet.ofList (loop.fields.map (·.pc) ++ loop.rows.toList.flatMap (·.reads))
  let tests := Std.HashSet.ofList (loop.rows.toList.flatMap (·.tests))
  let narrow := Std.HashSet.ofList (loop.rows.toList.flatMap (·.narrow))
  let steps ← loop.body.mapM fun pc => do
    let stmt ← match e.proc.code[pc]! with
      | .jump dst => pure (Statement.jump (fast dst))
      | .step op yes no => do
        if tests.contains pc then pure (Statement.jump (fast yes))
        else
          let step ← emitOp e plans pc op yes no mode (reads.contains pc) (narrow.contains pc)
          pure (step.retarget (label yes) (fast yes))
      | _ => throw "unexpected terminal in a counted byte loop"
    return Statement.mark (fast pc) ++ " " ++ redirect pc stmt
  return Statement.join "\n" ((Statement.mark (fast loop.head) ++ " " ++ redirect loop.head test) :: steps)

private def Emitter.bytePredicateRun (e : Emitter) (p : BytePredicateRun.Plan) (original : Statement) : Statement := Id.run do
  let index := e.place p.index
  let view := e.place p.view
  let bound := e.arg p.limit
  let byte := e.place p.byte
  let data := view ++ ".data[(size_t)" ++ index ++ "]"
  let constant := fun (x : Nat) => "UINT64_C(" ++ toString x ++ ")"
  let mask := p.mask.bits
  let val := p.mask.value
  let wide := fun b => constant (BytePredicateRun.broadcast b).toNat
  -- Enter only from the accepting edge. One scalar iteration keeps a lone
  -- accepted byte between two other classes off the wide path.
  let target := label p.head ++ "_predicate"
  let path := original.retarget (label p.head) target ++ "\n" ++ Statement.mark target ++ " {\n"
  let path := path ++ "  if (" ++ index ++ " >= " ++ bound ++ " || " ++ index ++ " >= " ++ view ++ ".len) " ++ go p.head ++ "\n"
  let path := path ++ "  " ++ byte ++ " = " ++ data ++ ";\n"
  let advance : Statement := "  ++" ++ index ++ ";\n"
  let path := if p.bumpFirst then path ++ advance else path
  let path := path ++ "  if ((" ++ byte ++ " & " ++ constant mask.toNat ++ ") != " ++ constant val.toNat ++ ") " ++ go p.mismatch ++ "\n"
  let path := if p.bumpFirst then path else path ++ advance
  let mut path := path ++ "  const uint64_t stop = " ++ bound ++ " < " ++ view ++ ".len ? " ++ bound ++ " : " ++ view ++ ".len;\n"
  for words in [8,1] do
    let bytes := toString (8*words)
    let mismatch := (List.range words).map fun i =>
      "((q[" ++ toString i ++ "] & " ++ wide mask ++ ") ^ " ++ wide val ++ ")"
    let loop := String.intercalate "\n" [
      "  while (stop - " ++ index ++ " >= " ++ bytes ++ ") {",
      "    uint64_t q[" ++ toString words ++ "]; (memcpy)(q, " ++ view ++ ".data + (size_t)" ++ index ++ ", sizeof q);",
      "    if (" ++ String.intercalate " | " mismatch ++ ") break;",
      "    " ++ index ++ " += " ++ bytes ++ "; " ++ byte ++ " = " ++ view ++ ".data[(size_t)" ++ index ++ " - 1];",
      "  }"]
    path := path ++ loop ++ "\n"
  return path ++ "} " ++ go p.head

private def Emitter.ordinaryReturn (e : Emitter) (ok : Bool) : Statement :=
  let publish := e.placeResults.filterMap fun i => do
    let s := e.proc.decl.args[i]!
    guard (e.proc.decl.liveOnExit ok s)
    return e.layout.transfer s.ty ("(*a" ++ toString i ++ ")") (e.place i)
  .text (String.intercalate " " (publish ++ [s!"return {ok};"]))

/-- The fast copy uses the same instruction renderer as its fallback. Its
    additional bounds facts hold only after the lowering plan's guard. -/
private def Emitter.versionBody (e : Emitter) (v : Optimizer.Version e.proc)
    (code : List (Instr × Nat)) (plans : List (List Nat)) (redirect : Nat → Statement → Statement) :
    Result (List Statement) := do
  let n := e.proc.code.size
  let (gate, pass, test) := match v.guard with
    | .iteration g =>
      let i := e.place g.index
      let tests := (i ++ " < " ++ e.arg g.limit) :: g.owners.map (fun s => i ++ " < " ++ e.place s ++ ".len")
      (n + v.header, n + v.region.first, String.intercalate " && " tests)
    | .entry g =>
      let limit := e.arg g.limit
      (2*n + v.header, n + v.header, e.place g.index ++ " <= " ++ limit ++ " && " ++ limit ++ " < " ++ e.place g.owner ++ ".len")
  let mut hot := [Statement.mark (label gate) ++ " if (" ++ test ++ ") " ++ go pass ++ " " ++ go v.header]
  for (ins,pc) in code do
    unless v.region.contains pc do continue
    let stmt ← match ins.retarget (v.region.target v.header n (gate != n+v.header) true pc) with
      | .step op yes no => emitOp e plans pc op yes no .ordinary (prechecked := v.unchecked pc)
      | .jump dst => pure (go dst)
      | .ret ok => pure (e.ordinaryReturn ok)
      | .fault => e.faultJump plans pc []
    hot := (Statement.mark (label (n+pc)) ++ " " ++ redirect pc stmt) :: hot
  return hot.reverse

private def versionGate (v : Optimizer.Version p) (n : Nat) : Nat :=
  (match v.guard with | .iteration _ => n | .entry _ => 2*n) + v.header

private structure WorkerCode where
  declarations : Statement
  first : Statement
  blocks : List Statement
  auxiliary : Statement

private def entryGate (pc : Nat) := label pc ++ "_entry"

private def spanFlag (pc : Nat) := s!"span_fit_{pc}"

private def indexPC (rows : List α) (pc : α → Nat) : Std.HashMap Nat α :=
  rows.foldl (fun index row => index.insert (pc row) row) {}

private def Emitter.bodyCode (e : Emitter) (code : List (Instr × Nat))
    (sites : List Parallel.Site) (plans : List (List Nat)) (mode : Optimizer.Body)
    (c : Loops.Worker.Context e.proc) (choice : Loops.Selection) : Result WorkerCode := do
  let r := e.loops
  let chosen := fun pc k => choice.kindAt? pc == some k
  let recordWords := e.recordWords
  let records := c.records.filter (fun pc _ => chosen pc .record)
  let folds := c.folds.filter (fun x => chosen x.head .linearFold)
  let strips := r.strips.filter (fun x => chosen x.header .strip)
  let copies := r.boundedCopies.filter (fun x => chosen x.head .copy)
  let counted := r.counted.filter (fun x => chosen x.head .counted)
  let structured := r.structuredLoops.filter (fun x => chosen x.head .structured)
  let short := c.short.filter (fun x => chosen x.head .short)
  let versions := r.versions.zipIdx.filterMap fun (v,index) => do
    let offer ← choice.offerAt? v.header
    guard (offer.kind == .version && offer.index == index)
    return v
  let finite := c.finite.filter (fun x => chosen x.head .finiteFma)
  let stripHeaders := indexPC strips (·.header)
  let stripLatches := indexPC strips (·.latch)
  let copyHeaders := indexPC copies (·.head)
  let copyLatches := indexPC copies (·.loop.postTest)
  let countedHeaders := indexPC counted (·.head)
  let countedLatches := indexPC counted (·.latch)
  let structuredHeaders := indexPC structured (·.head)
  let shortHeaders := indexPC short (·.head)
  let foldHeaders := indexPC folds (·.head)
  let mut gates : Std.HashMap String (String × (Option Nat → Bool)) := {}
  let mut spanSites : Std.HashMap Nat String := {}
  let mut declarations := #[]
  for o in choice.chosen do
    if o.entersFrom none then gates := gates.insert (label o.entry) (entryGate o.entry,o.entersFrom)
    if let some c := r.sharedSpanAt? choice o.entry then
      let flag := spanFlag o.entry
      declarations := declarations.push (Statement.text s!"  bool {flag} = false;")
      for access in c.spans do spanSites := spanSites.insert access.pc flag
  for v in versions do
    gates := gates.insert (label v.header) (label (versionGate v e.proc.code.size),
      fun source => source.all (fun pc => pc != v.header && !v.region.contains pc))
  let enter := fun source name => match gates[name]? with
    | some (gate, eligible) => if eligible source then gate else name
    | none => name
  let redirect := fun pc (text : Statement) =>
    if gates.isEmpty then text else text.mapJumps (enter (some pc))
  let mut body := #[]
  let mut next := 0
  for (ins,i) in code do
    if sites.any (fun s => s.inside i) then continue
    let stmt : Statement ← match ins with
      | .ret ok => pure (e.ordinaryReturn ok)
      | .fault => e.faultJump plans i []
      | .jump pc =>
        if stripLatches.contains i then
          pure (.jump (label pc ++ "_scalar"))
        else pure (go pc)
      | .step op yes no =>
        match if chosen i .counterCycle then r.cycles.rewrite? i op yes no else none with
        | some (.advance key) =>
          let index := e.place key.index
          let limit := e.arg key.limit
          pure (Statement.text s!"if ({index} < {limit}) {index} = {limit}; " ++ go key.finish)
        | some (.jump target) => pure (go target)
        | none => emitOp e plans i op yes no mode (spanFit := spanSites[i]?)
    let stmt := (stripHeaders[i]?).elim stmt fun loop => e.strip loop stmt
    let stmt := (foldHeaders[i]?).elim stmt fun loop =>
      e.linearByteFold loop ++ "\n" ++ stmt
    let stmt := if chosen i .byteRun then (r.patterns.byteRuns[i]?).elim stmt (e.bytePredicateRun · stmt) else stmt
    let stmt := (copyLatches[i]?).elim stmt fun site =>
      .target Target.speed (stmt.retarget (label site.head) (label site.head ++ "_copy_scalar")) stmt
    let stmt := (copyHeaders[i]?).elim stmt fun site => e.boundedCopy site stmt
    let mut scalar := (r.patterns.loops.get? i).elim stmt fun
      | .repeatStore loop => if chosen i .repeatStore then e.repeatedStore loop stmt else stmt
      | .countShifts loop => if chosen i .countShifts then e.countShifts loop else stmt
      | .moveBytes loop => if chosen i .move then e.byteMove loop stmt else stmt
    if i ≥ next then
      if let .step (.load _ source (.lit _)) _ failure := ins then
        if let some group := LoadRuns.atPC? e.proc source i failure then
          scalar ← e.fastLoads group scalar
          next := i + group.reads.length
    let text ← (structuredHeaders[i]?).elim (pure scalar) fun l =>
      e.structuredLap plans mode l
    let text := (countedLatches[i]?).elim text fun l =>
      text.retarget (label l.head) (countedScalar l.head)
    let text := (countedHeaders[i]?).elim text fun l =>
      e.countedGate l text
    let text := finite.elim text fun row =>
      if row.head == i then e.finiteLoop row text
      else if row.back == i then text.retarget (label row.head) (label row.head ++ "_scalar")
      else text
    let text := match ins with
      | .jump dst => if (records[dst]?).any (·.back == i) then text.retarget (label dst) (recordScalar dst) else text
      | _ => text
    let text := (records[i]?).elim text fun plan =>
      Statement.text (e.recordGate recordWords plan) ++ .mark (recordScalar i) ++ " " ++ text
    let text := if chosen i .equalFields then
      (r.patterns.equalFields.get? i).elim text (fun s => Statement.text (Scan.equalPrefix e s) ++ "\n" ++ text)
      else if chosen i .predicate then
        (r.patterns.predicates[i]?).elim text (fun s => Statement.text (Scan.predicate e s) ++ "\n" ++ text)
      else text
    let original := Statement.mark (label i) ++ " " ++ text
    let gate := Statement.mark (entryGate i) ++ " "
    let text ← match choice.kindAt? i with
      | some .span => do
        let some c := r.sharedSpanAt? choice i | unreachable!
        pure (gate ++ LoopOrdered.preflight e c (spanFlag i) (choice.minimumTrips i) ++ "\n" ++ original)
      | some .ordered => do
        let some plan := e.loops.orderedAt? choice i | unreachable!
        pure (gate ++ (← LoopOrdered.render e plans mode plan (choice.minimumTrips i)) ++ "\n" ++ original)
      | some .lanes => do
        let some plan := e.loops.lanesAt? choice i | unreachable!
        pure (gate ++ Statement.text (LoopLanes.render plan e.place e.arg e.admittedByteLoans e.layout.namePrefix (choice.minimumTrips i)) ++ "\n" ++ original)
      | some .channels => do
        let some plan := e.loops.channelsAt? choice i | unreachable!
        pure (gate ++ ChannelLoop.render e plan ++ "\n" ++ original)
      | some .affine => do
        let some plan := e.loops.affineAt? choice i | unreachable!
        pure (gate ++ (← affineLoop e plan original plans))
      | some .short => do
        let some trip := shortHeaders[i]? | unreachable!
        pure (gate ++ (← e.shortLap plans mode trip) ++ "\n" ++ original)
      | _ => pure original
    body := body.push (redirect i text)
  let countedBodies ← counted.mapM (e.countedBody plans mode redirect)
  let fast ← versions.mapM (fun v => e.versionBody v code plans redirect)
  return ⟨Statement.join "\n" declarations.toList, .jump (enter none (label 0)), body.toList,
    Statement.join "\n" (fast.flatten ++ countedBodies)⟩

/-- Conditional code shares ordinary blocks, fallbacks and cleanup labels
    across target profiles. Label use is tracked through the alternatives. -/
private def WorkerCode.under (test : String) (a b : WorkerCode) : WorkerCode :=
  let branch := fun x y => if x == y then x else Statement.target test x y
  ⟨branch a.declarations b.declarations, branch a.first b.first, a.blocks.zipWith branch b.blocks,
    branch a.auxiliary b.auxiliary⟩

private def Emitter.emitBody (e : Emitter) (tableWords : TableReader) (code : List (Instr × Nat))
    (sites : List Parallel.Site) (plans : List (List Nat)) (frame : SelectedFrame e.proc)
    (declaration : String) (entry : List String := []) :
    Result String := do
  let (_,base) :: alternatives := frame.targets | unreachable!
  let lower := e.bodyCode code sites plans frame.variant.mode frame.context
  let blocks ← lower base
  let key := fun (s : Loops.Selection) => s.chosen.map fun o => (o.entry,o.kind,o.index)
  let mut rendered := [(key base,blocks)]
  let mut body := blocks
  let mut uniform := true
  for (target,choice) in alternatives do
    let id := key choice
    if uniform && id == key base then continue
    uniform := false
    let variant ← match rendered.lookup id with
      | some existing => pure existing
      | none => lower choice
    if rendered.lookup id |>.isNone then rendered := (id,variant) :: rendered
    body := variant.under (LoopTarget.test target) body
  let entry := entry.map Statement.text
  let entry := (e.finiteCaller.map e.finitePrelude).toList ++ entry
  let entry := match e.bytePrefix with
    | none => entry
    | some fields =>
      let test := match byteExtent? fields.fields.need with
        | some extent => "if (" ++ e.place fields.source ++ ".len < UINT64_C(" ++ toString extent ++ ")) "
        | none => ""
      entry ++ ["  " ++ test ++ go fields.failure]
  let exits ← plans.zipIdx.mapM fun (plan,i) => do
    let drops ← plan.mapM fun slot => do return e.layout.drop (← e.typeAt slot) (e.place slot)
    return Statement.mark ("F" ++ toString i) ++ " " ++ String.intercalate " " (drops ++ ["return -1;"])
  let locals := e.proc.decl.locals.zipIdx.filterMap fun (s,j) => do
    let i := e.argumentCount + j
    if let some (.literal b) := s.byteSource then some (e.byteLiteralDecl i b)
    else if s.byteSource.isSome then none
    else if e.fieldHomes.contains i || e.discardedDivResults.contains i || e.recordFields.any (fun p => (p.field? i).isSome) then none else
      let ty := if e.lowWords.contains i then "uint32_t" else e.layout.ctype s.ty
      some ("  " ++ ty ++ " " ++ e.place i ++ ";")
  let staged := e.placeResults.map fun i => "  " ++ e.layout.ctype e.proc.decl.args[i]!.ty ++ " " ++ e.place i ++ ";"
  let prelude := ((← e.tabulation tableWords) ++ staged ++ locals ++ e.storagePrelude).map Statement.text
  let present := fun (s : Statement) => match s with | .text "" => [] | _ => [s]
  let lines := prelude ++ present body.declarations ++ entry ++ ["  " ++ body.first] ++ body.blocks ++
    present body.auxiliary ++ exits
  return C.function declaration lines

private def WorkerPlan.emitWorker (w : WorkerPlan) (read : LinearByteFold.ReadTable)
    (prototype : String) (code : List (Instr × Nat))
    (sites : List Parallel.Site) : Result String := do
  let e := w.toEmitter
  let plans ← e.cleanups code
  let call := fun (suffix : String) (values : List Nat) =>
    let args := (List.range e.argumentCount).map fun i =>
      (if values.contains i && !e.valueInputs.contains i then "*a" else "a") ++ toString i
    e.toModule.symbol e.proc.decl.name ++ suffix ++ "(" ++ String.intercalate ", " ((if e.banked then ["banks"] else []) ++ args) ++ ")"
  let dispatch := if w.bodies.any (fun f => f.variant == .range) then
      let gate := String.intercalate " && " <| e.ranges.guards.map fun (owner,n) =>
        e.place n ++ " <= " ++ e.place owner ++ ".len"
      ["  if (" ++ gate ++ ") return " ++ call "_range" [] ++ ";"]
    else []
  let mut definitions := #[]
  for body in w.bodies do
    let frame := body.variant.frame e
    let signature := match body.variant with
      | .ordinary => prototype
      | .range => w.prototype .range "_range"
      | .checked => w.prototype .checked "_checked" true
      | .full => w.prototype .full "_full"
      | .finite => w.prototype .finite "_finite"
    let entry := if body.variant == .ordinary then dispatch else []
    let text ← frame.emitBody read code sites plans body signature entry
    definitions := definitions.push (if body.variant == .finite then
        "#if " ++ finiteFmaTarget ++ "\n" ++ text ++ "\n#endif"
      else text)
    if body.variant == .checked then
      let wrapper := [prototype ++ " {"] ++ dispatch ++
        ["  return " ++ call "_checked" (e.checkedInputs.getD []) ++ ";", "}"]
      definitions := definitions.push (String.intercalate "\n" wrapper)
  return String.intercalate "\n\n" definitions.toList

-- A checked resident procedure returns the selected item on both ordinary
-- exits. Lend its initialized C slot directly. A fault may instead discharge
-- the other parked owners, so faulting workers retain the cursor/unwind body.
private def Emitter.residentBody? (e : Emitter) (prototype : String) :
    Result (Option String) := do
  if e.banked then return none
  let some edit := e.graph.residentEdits.lookup e.proc.decl.name | return none
  if e.faulty.contains e.proc.decl.name then return none
  let .buf elem ← e.typeAt edit.root | return none
  let root := e.place edit.root
  let first := e.place edit.first
  let count := e.place edit.count
  let index := e.place edit.index
  let cell := e.layout.typedCell elem root (first ++ " + " ++ index)
  let values := e.inputs[edit.target]?.getD []
  let actual := fun pos value => (if values.contains pos then "" else "&") ++ value
  let arguments := actual 0 cell :: edit.stateArgs.zipIdx.map (fun (i,j) => actual (j+1) (e.place i))
  let symbol := e.toModule.symbol edit.target
  return some (prototype ++ " {\n  if (" ++ first ++ " > " ++ root ++ ".len || " ++ count ++
    " > " ++ root ++ ".len - " ++ first ++ " || " ++ index ++ " >= " ++ count ++
    ") return false;\n  return " ++ symbol ++ "(" ++ String.intercalate ", " arguments ++ ");\n}")

/-- Private banks are owned by this activation. The body borrows their
    addresses, so ordinary returns and fault returns use the same disposal. -/
private def Emitter.activation (e : Emitter) (prototype body : String) (count : Nat) : String :=
  let args := List.range e.argumentCount
  let rows := args.map e.bank ++ (List.range count).map (fun i => s!"&locals[{i}]")
  let target := e.toModule.symbol e.proc.decl.name ++ "_body"
  let call := target ++ "(" ++ String.intercalate ", " ("frame" :: args.map (fun i => s!"a{i}")) ++ ")"
  let cleanup := e.frames.dispose e.proc.decl.name "locals" e.argumentCount count
  let lines := [
    s!"  struct vive_row locals[{count}]" ++ " = {0};", s!"  vive_init_private(locals, {count});",
    "  struct vive_row *frame[] = {" ++ String.intercalate ", " rows ++ "};",
    s!"  int status = {call};"] ++ cleanup ++ ["  return status;"]
  body ++ "\n\n" ++ C.function prototype (lines.map Statement.text)

private def WorkerPlan.emit (w : WorkerPlan) (read : LinearByteFold.ReadTable)
    (prototype : String) (sites : List Parallel.Site) :
    Result String := do
  let e := w.toEmitter
  if let some (.linked worker) := e.proc.decl.nativeLeaf then
    let slots := List.range e.proc.decl.args.length
    let params := String.intercalate ", " ("struct vive_row *const *" :: slots.map fun _ => "void *")
    let args := slots.map fun i => (if e.valueInputs.contains i then "(void *)&a" else "(void *)a") ++ toString i
    let args := (if worker.banks then "banks" else "NULL") :: args
    return s!"struct vive_row;\nextern int {worker.symbol}({params});\n" ++
      C.function prototype [.text ("  return " ++ worker.symbol ++ "(" ++ String.intercalate ", " args ++ ");")]
  if let some (.ambient op) := e.proc.decl.nativeLeaf then
    return ambientBody op prototype (fun i => if e.valueInputs.contains i then s!"a{i}" else s!"(*a{i})")
  if let some (.assembly variants) := e.proc.decl.nativeLeaf then
    return e.assemblyBody prototype variants
  if let some symbol := e.proc.decl.foreignSymbol then
    return e.foreignBody prototype symbol e.graph.records
  if let some body ← e.residentBody? prototype then return body
  let w := {w with discardedDivResults := SlotUse.discardedDivResults e.proc}
  let code ← e.proc.reachable
  let privateBanks := e.frames.privateBanks[e.proc.decl.name]?
  let body ← w.emitWorker read (if privateBanks.isSome then w.prototype .ordinary "_body" else prototype) code sites
  return privateBanks.elim body (e.activation prototype body)

def WorkerBody.render (l : Lowering) (inlineRoot : Option String)
    (tableWords : TableReader) (prepared : LinearByteFold.PreparedKernels)
    (scanDefinitions : List Scan.Kernel → Result (List String)) : Result (List String) := do
  let read := LinearByteFold.reader l.graph tableWords
  let workers := l.selectWorkers read prepared
  let signatures := workerPrototypes workers inlineRoot
  let declarations := signatures.flatMap fun (e, prototype) =>
    [prototype ++ ";"] ++ (if e.bodies.any (fun f => f.variant == .full) then [e.prototype .full "_full" ++ ";"] else []) ++
      (if e.finiteRow.isSome then ["#if " ++ finiteFmaTarget ++ "\n" ++ e.prototype .finite "_finite" ++ ";\n#endif"] else [])
  let definitions ← signatures.mapM fun (e, prototype) => do
    let sites ← (Parallel.gates e.proc).mapM (Parallel.site e.proc)
    let body ← e.emit read prototype sites
    if sites.isEmpty then return body
    let helpers ← sites.mapM (e.toEmitter.joinTrampoline)
    return String.intercalate "\n\n" (helpers ++ [body])
  let mut scans := []
  for w in workers do
    if w.libraryScans then
      if w.finiteCaller.isSome then scans := .finite :: scans
      for ins in w.proc.code do
        if let .step (.octetFind _ _ _ reverse) .. := ins then
          scans := (if reverse then .rfind else .find) :: scans
      for (pc, plan) in w.loops.patterns.predicates.toList do
        if plan.predicate.isAscii && w.uses .predicate pc then scans := .ascii :: scans
      for ⟨pc, plan⟩ in w.loops.patterns.equalFields.toList do
        if plan.order?.isNone && w.uses .equalFields pc then scans := .equal :: scans
  let kernels ← scanDefinitions scans.eraseDups
  let helpers := (workers.find? (·.uses .copy)).toList.map fun e => boundedCopyHelper e.copySymbol
  let packed := workers.flatMap fun w => w.loops.affine.toList.filterMap fun p => do
    guard (w.uses .affine p.entry)
    return w.toEmitter.packedTranspose p.entry (← p.transposeCopy?)
  let packed := if packed.isEmpty then [] else ["#if VV_HAS_BUILTIN(__builtin_shufflevector)"] ++ packed ++ ["#endif"]
  let headers := if workers.any (fun w => w.proc.decl.nativeLeaf matches some (.ambient _)) then ["#include \"ieee.h\""] else []
  return String.intercalate "\n" (headers ++ kernels ++ packed ++ declarations ++ helpers) :: definitions

end Native
end Vive.Core
