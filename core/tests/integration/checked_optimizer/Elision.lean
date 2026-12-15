-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.EffectSummary
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.Optimize.Loops.Lanes.Separation
import Vive.Compiler.Load
import Vive.Core.Native.GuardedAccess
import Vive.Core.Native.ByteTable
import Vive.Core.Native.BoundsProof

open Vive.Core Optimizer

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def source := "
proc take in a:bytes b:bytes i:word out?:word ok = out err =
  locals n:word
  bytes.len n a
  lt i n ?
  bytes.load out a i ?
  return ok
end
proc fields in a:bytes n:word out?:word ok = out err =
  locals i:word x:word sum:word
  set sum 0
  set i 0
loop:
  lt i n -> add_one done
add_one:
  bytes.read x a i u32le ?
  add sum sum x
  bytes.read x a i u16le ?
  add sum sum x
  add i i 1
  jump loop
done:
  set out sum
  return ok
end
proc call_fields in a:bytes b:word c?:word ok = c err =
  call fields a[0,4] b c ?
  return ok
end
proc seek in a:slice<u8> needle:u8 at?:word ok = at err =
  slice.rfind_byte at a needle ?
  return ok
end
proc sample in a:slice<u8> needle:u8 out?:word ok = out err =
  locals i:word
  call seek a needle i ?
  slice.read out a i u8 ?
  return ok
end
proc copied in a:slice<u8> needle:u8 out?:word ok = out err =
  locals i:word index:word
  call seek a needle i ?
  set index i
  slice.len i a
  slice.read out a index u8 ?
  add out out i
  return ok
end
"

/-- Replay a stale producer proposal after changing just the instruction
    or an earlier branch. Refused reads must still have a distinct edge. -/
private def scalar (g : Checked) : IO Unit := do
  let pr ← IO.ofExcept (run g "take")
  let some w := pr.procedures.find? (·.proc.decl.name == "take") | throw (IO.userError "take")
  let p := w.proc
  let some pc := p.code.findIdx? (fun i => i matches .step (.byteLoad ..) ..) | throw (IO.userError "no load")
  let .step (.byteLoad d a idx _) yes no := p.code[pc]! | throw (IO.userError "load")
  check (w.inBounds pc && yes != no) "missing initial proof or refusal edge"
  let test := fun (code : Array Instr) => do
    let q := p.withCode code
    let worker : CallBounds.Worker := {proc := q,ranges := Range.select q}
    let evidence : Elision.Evidence worker := {
      graph := pr.graph, inputs := pr.inputs, summary := pr.effects,
      basic := Elision.start q pr.graph pr.inputs true,
      returned := Thunk.mk fun _ => none, groups := [],window := none,
      stored := StoredWord.analyze q, extents := Elision.incoming pr.graph "take" pr.inputs {},
      gaps := GapPlan.planAccesses q (fun _ => false)}
    check (!(Elision.validate evidence w.bounds).at pc .ordinary) "stale address accepted"
  for op in [Op.byteLoad d a idx .u32le, .byteLoad d 1 idx .u8, .byteLoad d a (.lit (-1)) .u8] do
    test (p.code.set! pc (.step op yes no))
    check ((Native.GuardedAccess.resolve w pc op .ordinary none).1 matches .checked) "wrong emitted address"
  test (p.code.map fun | .step (.cmp ..) dst _ => .jump dst | i => i)
  -- Success and refusal at the same target still supply opposite inequalities.
  test (p.code.map fun | .step (.cmp f x y) dst _ => .step (.cmp f x y) dst dst | i => i)
  let summary : ReturnBounds.Summary := ⟨"first",[⟨0,2,1⟩],[]⟩
  check ((summary.forCall p.decl "second").isNone) "reused a different concrete worker"
  check ((ReturnBounds.Fact.map? ⟨0,1,1⟩ [0,1,1]).isNone) "ignored a later alias restoring the index"
  let reads : BitDemand.Plan := {windows := .ofList [(pc,.full .u64le)]}
  check ((reads.read pc .u8).layout == .u8) "reused the footprint of a wider field"

/-- Carry two independent bounds through a long chain of assignments.
    A one-byte-short promise misses the last possible read. -/
private def separatedBounds : IO Unit := do
  let chain := String.join (List.replicate 16384 "  add n n i\n")
  let source := "proc run in v:bytes i:word out?:word ok = out err =
  locals n:word
  bytes.len n v
  le 27 n ?
  lt i 24 ?
" ++ chain ++ "  bytes.read out v i u32le ?
  add out out n
  return ok
end"
  for (text,fits) in [(source,true),(source.replace "le 27" "le 26",false)] do
    let g ← IO.ofExcept (Vive.Compiler.fromSource text)
    let p ← IO.ofExcept (g.procedure "run")
    let some pc := p.code.findIdx? (· matches .step (.byteLoad ..) ..) | throw (IO.userError "missing read")
    let sites := Elision.selectSites p .opaque {} {} #[pc]
    check (sites.pcs.contains pc == fits) "separate length and index guards lost their full-width endpoint"

/-- A failed extent proof cannot hide a guard added between loops.
    Each store also has its own preceding read as evidence. -/
private def repeatedBounds : IO Unit := do
  let body := "  for i in ..count\n    pos := 4 *% i\n    data.u32le[@pos] = data.u32le[@pos] ^ key\n"
  let g ← IO.ofExcept (Vive.Compiler.fromSource (
    "fn run(edit data:mutbytes, count key:word)\n" ++ body ++ body ++ body ++
    "  guard count <= data.len >> 2\n" ++ body))
  let p ← IO.ofExcept (g.procedure "run")
  let pcs := p.code.zipIdx.filterMap fun (ins,pc) => (Access.atInstr ins).map fun _ => pc
  for order in [pcs,pcs.reverse] do
    let sites := Elision.selectSites p .opaque {} {} order
    check ((pcs.map sites.pcs.contains).toList matches [false,true,_,true,_,true,true,true])
      "a repeated access lost its check or ignored its guard"

/-- Every assignment reads the old value twice. The saved index must
    survive a later overwrite, even after many substitutions. -/
private def sharedOperands (width : Nat) : IO Unit := do
  let mut env : Loops.Affine.Point.Env := {parameter := fun _ => none}
  env := env.put 0 (.coordinate 0)
  for _ in [:40] do
    env := Loops.Affine.Point.advance width env (.bin .add 0 (.reg 0) (.reg 0)) [0]
  env := Loops.Affine.Point.advance width env (.set 1 (.reg 0)) [1]
  env := env.clear [0]
  check ((env.get 0).isNone && (env.get 1).any (fun v => v.eval (fun _ => 3) (fun _ => 0) == 3*2^40))
    "lost the old index at a shared operand"

private def guarded (g : Checked) : IO Unit := do
  let inputs := InputPlan.analyze g
  let minima := fun root size => Loops.validateExtents g root inputs (.ofList [("fields",[(0,size)])])
  check ((minima "call_fields" 4).getD "fields" [] == [(0,4)]) "lost incoming extent"
  check ((minima "fields" 4).getD "fields" [] == [] && (minima "call_fields" 5).getD "fields" [] == [])
    "a root or shorter incoming view cannot authorize the guard"
  let p ← IO.ofExcept (g.procedure "fields")
  let info := Loops.discover p
  let r := info.regions[0]!
  let effects := EffectPlan.build g inputs
  let defs := Loops.Definitions.build p effects info
  let f := defs.facts r
  let some t := f.trip | throw (IO.userError "no trip")
  let s := f.accesses[0]!
  let candidate : Loops.Ordered.Counted := {trip := t,spans := #[s],fit := {separate := #[s]}}
  check ((candidate.approve? p r).any (·.validates defs)) "matching guarded span rejected"
  -- Consistent span and trip metadata still cannot authorize changing the
  -- actual index update on the backedge, or silently crossing a new entry.
  let changed := p.withCode (p.code.map fun
    | .step (.bin .add d x (.lit 1)) yes no => .step (.bin .add d x (.lit 2)) yes no
    | ins => ins)
  check (candidate.approve? changed r).isNone "the trip no longer governs the original backedge"
  for altered in [{s with width := 1}, {s with step := 0}, {s with view := s.view + 1}] do
    let forged := {candidate with spans := #[altered], fit := {separate := #[altered]}}
    check (forged.approve? p r).isNone "guarded access no longer matches the checked loop"
  let short := {candidate with fit := {windows := #[⟨s.view,0,1⟩]}}
  check ((short.approve? p r).any fun a => a.fit.windows.isEmpty && a.fit.separate == #[s])
    "a short window must restore the four-byte field guard"
  let packed := {candidate with bulk := some ⟨.copy s,.view s,[],.done,false⟩}
  check (packed.approve? p r).isNone "overlapping fields were treated as contiguous bytes"
  let projection : Loops.Affine.Projector p := ⟨effects,defs.slotTable⟩
  let some plan := (projection.project info #[f]).1[0]? | throw (IO.userError "no affine strip")
  let stage := plan.stages[0]!
  let reduced := {stage with accesses := stage.accesses.map (fun a => {a with width := 1})}
  let .ok changed := Loops.Affine.Plan.certify p {plan.toRegion with stages := #[reduced]} .strip 8
    | throw (IO.userError "no legal strip")
  let table := defs.slotTable.get
  check (plan.validates info projection && (plan.approve? table).isSome &&
    !changed.validates info projection && (changed.approve? table).isNone) "affine guard used the wrong field width"
  let some inc := p.code.findIdx? (fun ins => ins matches .step (.bin .add _ _ (.lit 1)) ..)
    | throw (IO.userError "missing counter update")
  let moved := {stage with actions := .site inc :: stage.body.toList.map Loops.Affine.Action.site}
  let .ok reordered := Loops.Affine.Plan.certify p {plan.toRegion with stages := #[moved]} .strip 8
    | throw (IO.userError "no reorderable strip")
  check (reordered.approve? table).isNone "an early increment exceeded the rectangle on its last lap"

/-- One branch advances by one byte and the other by two. A width gate
    can protect one stride only while the selector stays fixed. -/
private def fixedStride : IO Unit := do
  let g ← IO.ofExcept (Vive.Compiler.fromSource "
proc run in src:bytes wide:word pos:word out?:word ok = out err =
  locals i:word v:word
  set i 0
head: eq wide 0 -> small large
small: bytes.load v src pos ?
  add pos pos 1
  jump test
large: bytes.read v src pos u16be ?
  add pos pos 2
test: lt 0 v ?
  add i i 1
  lt i 64 -> head done
done: set out pos
  return ok
end")
  let pr ← IO.ofExcept (run g "run")
  let some w := pr.procedures.find? (·.proc.decl.name == "run") | throw (IO.userError "missing loop")
  for o in w.loops.offers do
    let .ordered (.counted r variants) := o.implementation | continue
    let some c := variants.find? (fun c => c.guards.contains (1,0)) | continue
    let changed := w.proc.withCode (w.proc.code.map fun
      | .step (.cmp .lt (.lit 0) _) yes _ => .step (.set 1 (.lit 1)) yes yes
      | ins => ins)
    check (c.toCounted.approve? changed r).isNone "ignored a selector change on a later iteration"
    return
  throw (IO.userError "lost the guarded one-byte stride")

private def bodylessKeep (g : Checked) : Checked :=
  {g with procs := g.procs.map fun q =>
    if q.decl.name == "keep" then
      let d := {q.decl with nativeLeaf := some (.linked {(default : LinkedCall) with symbol := "other"})}
      CheckedProc.ofCode d #[] #[] #[] q.graph.calls
    else q}

/-- Payload writes keep the bound. Exchanging owners or replacing the
    helper with a linked declaration invalidates this same loop offer. -/
private def loopCall : IO Unit := do
  let source := "proc keep in table:owner other:owner ok = err =
  locals temp:owner
  owner.store table 0 1 else exchange
  return ok
exchange:
  move table temp
  move other table
  move temp other
  return err
end
proc run in table:owner other:owner n:word out?:word ok = out err =
  locals i:word x:word
  set i 0
head: call keep table other ?
  owner.load x table i ?
  add i i 1
  lt i n -> head done
done: set out x
  return ok
end"
  let g ← IO.ofExcept <| Vive.Compiler.fromSource source
  let pr ← IO.ofExcept (run g "run")
  let some w := pr.procedures.find? (·.proc.decl.name == "run") | throw (IO.userError "missing loop")
  let changed ← IO.ofExcept <| Vive.Compiler.fromSource <| source.replace "return err" "return ok"
  let linked := bodylessKeep g
  for o in w.loops.offers do
    let .ordered (.counted r #[c]) := o.implementation | continue
    check (!c.requires.isEmpty && c.supported w.elisions.descriptors) "missed a preserving local return"
    let rejoin := w.proc.withCode (w.proc.code.map fun
      | .step (.call name ts args ws) yes _ => .step (.call name ts args ws) yes yes
      | ins => ins)
    check (c.toCounted.approve? rejoin r w.elisions.descriptors).isNone "ignored replacement on refusal"
    for program in [changed,linked] do
      let known := Elision.descriptors (CallFrame.bodies program) w.proc
      check (!c.supported known && (c.toCounted.approve? w.proc r known).isNone)
        "borrowed a stale preservation proof for an exchanged or imported owner"
    return
  throw (IO.userError "lost a stream across a payload write")

private def reentry : IO Unit := do
  let g ← Vive.Compiler.load "tests/integration/ordered_loops/transfers.vive"
  let pr ← IO.ofExcept (run g "shared_spans")
  let some w := pr.procedures.find? (·.proc.decl.name == "shared_spans") | throw (IO.userError "missing loop")
  for o in w.loops.offers do
    let .ordered (.shared r c) := o.implementation | continue
    -- Bypass the preflight on the next outer lap after resetting the cursor.
    let code := w.proc.code.mapIdx fun pc ins => match ins with
      | .step op yes no =>
        if yes == r.header && !r.contains pc then .step op c.trip.body no else ins
      | _ => ins
    let q := w.proc.withCode code
    let some valid := c.toCounted.approve? q r | throw (IO.userError "changed the inner recurrence")
    check (Loops.Ordered.Plan.counted r #[valid]).sharedSpan?.isNone "retained a stale preflight flag"
    return
  throw (IO.userError "no shared span")

private def provider : IO Unit := do
  let g ← IO.ofExcept (Vive.Compiler.fromSource "
extern c proc observe = audit_index in i:word ok = err =
proc read in v:bytes i:word out?:word ok = out err =
  locals n:word
  bytes.len n v
  lt i n ?
  call observe i -> take take
take:
  bytes.load out v i ?
  return ok
end")
  let lower ← IO.ofExcept (Native.Lowering.prepare g "read" "" false)
  let proof := Native.Bounds.inspect lower
  let [provider] := proof.providers | throw (IO.userError "provider obligations missing")
  check (proof.providerTables && !proof.sourceTables && proof.ordinary == 1 && provider.byValue &&
    provider.retained == [0]) "lost native index retention on success or refusal"
  let other := {lower with procedureIds := lower.procedureIds.insert "observe" 9}
  check (!(Native.Bounds.inspect other).providerTables) "an unresolved native identity is not coverage"

/-- Moving buffers preserves only their common bounds. A linked
    worker with the same signature can replace them on either return. -/
private def specializedCall : IO Unit := do
  let weave ← IO.FS.readFile "bench/optimizer/call-bounds/weave.vive"
  let helper := "proc keep in src:owner dst:owner ok = err =
  locals tmp:owner
  move dst tmp
  move src dst
  move tmp src
  return ok
end\n"
  let body := helper ++
    weave.replace "  set poison 0" "  set poison 0\n  call keep src dst -> resume resume\nresume:"
  let g ← IO.ofExcept (Vive.Compiler.fromSource body)
  let lower ← IO.ofExcept (Native.Lowering.prepare g "run" "" false)
  let some w := lower.workerFrames.find? (·.proc.decl.name == "run") | throw (IO.userError "missing caller")
  let [pc] := w.direct | throw (IO.userError "missing clamped entry")
  let .step (.call name _ args []) .. := w.proc.code[pc]! | throw (IO.userError "missing call")
  check (w.usesDirect pc name args [] && !w.usesDirect pc name args.reverse []) "aliased direct-call operands"
  let linked := bodylessKeep g
  let direct := fun p => (CallBounds.directCalls (CallBounds.plan p)).getD "run" []
  check (!(direct g).isEmpty && (direct linked).isEmpty) "trusted an absent body to preserve capacity"
  let short ← IO.ofExcept <| Vive.Compiler.fromSource (body.replace "owner.new dst n" "owner.new dst capacity")
  check (direct short).isEmpty "transported a bound from just one input"

private def independentEdits : IO Unit := do
  let g ← Vive.Compiler.load "tests/integration/objects/storage.vive"
  let plan ← IO.ofExcept (Native.Lowering.prepare g "reuse_tag" "" false)
  let some w := plan.workerFrames.find? (·.proc.decl.name == "recycle") | throw (IO.userError "missing editor")
  check (!w.recordFields.contains 0 && w.recordFields.contains 1)
    "reusing one product's local after pack must leave the other product in place"

private def narrowStores : IO Unit := do
  let g ← IO.ofExcept (Vive.Compiler.fromSource
    "fn narrow(x:u16, edit dst:mutbytes)\n  dst.u16le[0] = word(x)\n\
     fn offset(x:word, table:bytes[], edit dst:mutbytes)\n  key := x & 65535\n  row := table[0]\n  dst.u16le[@row.len] = key\n\
     fn block(x:word, edit dst:mutbytes)\n  base := x & 65532\n  for i in ..4\n    dst.u16le[@2*i] = base + (i & 3)\n\
     fn limited(n:word, edit dst:mutbytes)\n  i := 0\n  while i < n\n    guard i < 3\n    i += 1\n  dst[0] = i + 252")
  for name in ["narrow", "offset", "block", "limited"] do
    let p ← IO.ofExcept (g.procedure name)
    let plan := StoredWord.analyze p
    let some (value,layout,pc) := p.code.toList.zipIdx.findSome? (fun (inst,pc) =>
      match inst with
      | .step (.byteStore _ _ value layout) .. => some (value,layout,pc)
      | _ => none) | throw (IO.userError "missing narrow store")
    check (plan.admits pc value layout) s!"lost the bound at the narrow store in {name}"

/-- A byte loop can run in order even when its destination starts one byte
    into the source. Only admitted loans separate these two descriptors. -/
private def selectedBytes : IO Unit := do
  let g ← IO.ofExcept (Vive.Compiler.fromSource "
fn masks(a:bytes, edit d:mutbytes, key n:word)
  src := a[..]
  dst := d
  for i in ..n
    x := src[i]
    dst[i] = match key
      11 => x ^ 15
      7 => x & 240
      _ => x | 9")
  let pr ← IO.ofExcept (run g "masks")
  let some w := pr.procedures.find? (·.proc.decl.name == "masks") | throw (IO.userError "masks")
  check (w.loops.offers.any fun o => match o.implementation with
    | .splitLanes s => s.arms.all fun p => !p.independentLaps false && p.independentLaps true
    | _ => false) "byte-map independence needs evidence for the source and destination"

private def wholeRows : IO Unit := do
  for n in [2,3] do
    let g ← IO.ofExcept (Vive.Compiler.fromSource s!"fn head(src:&u8[2]):bytes => src[..]
fn pick(a:&u8[2], b:&u8[{n}], i:word):word
  left := head(a)?
  rows:bytes[] := [left b[..]]
  row := rows[i]
  return row.len")
    let workers ← IO.ofExcept (run g "pick")
    let p ← IO.ofExcept (workers.graph.procedure "pick")
    check ((Native.ByteTable.plan p workers.effects.procedure?).isEmpty == (n != 2))
      "whole-array loans share a table width exactly when their counts agree"

def BoundsTests.elision : IO Unit := do
  wholeRows
  selectedBytes
  narrowStores
  independentEdits
  reentry
  fixedStride
  loopCall
  specializedCall
  provider
  let g ← IO.ofExcept (Vive.Compiler.fromSource source)
  scalar g
  separatedBounds
  repeatedBounds
  sharedOperands 2
  guarded g
  for entry in ["sample","copied"] do
    let pr ← IO.ofExcept (run g entry)
    let some w := pr.procedures.find? (·.proc.decl.name == entry) | throw (IO.userError entry)
    check (w.bounds.contains .returned) s!"{entry}: successful reverse search lost its slice-relative index"
  IO.println "Stale scalar, incoming, aliased, and guarded bounds claims retained their checks."
