import Vive.Compiler.Load
import Vive.Compiler.Entries
import Vive.Compiler.Optimization.Banks.Plan
import Vive.Compiler.Optimization.Lowering
import Vive.Core.KeyLower
import Vive.Core.Optimize.ImportBody
import Vive.Core.Optimize.Pipeline
import Vive.Core.Run

open Vive.Core

-- Closed operand comparisons must also reduce in the kernel.
example : (Operation.set 0 (.reg 3) : Op) ≠ .set 0 (.lit 3) := by decide

@[noinline] private def elisions (graph : Checked) (name : String) : Result (List Bool) := do
  let compiled ← Optimizer.run graph name
  let some worker := compiled.procedures.find? (·.proc.decl.name == name) | throw name
  return worker.proc.code.toList.zipIdx.filterMap fun (ins,pc) =>
    (Optimizer.Access.atInstr ins).map fun _ => worker.inBounds pc

private def bounds (source : Checked) (name : String) : Result (List Bool) := do
  elisions (← lowerKeys source name) name

private def certified (graph : Checked) (name : String) : IO Unit := do
  let target ← IO.ofExcept (Vive.Compiler.Optimization.beforeLayout graph name)
  let choices := Vive.Compiler.Optimization.selectedChoices target
  if let .error gap := Vive.Compiler.Optimization.inspectGraph graph target.graph name (picks := choices) then
    throw (IO.userError s!"{name} failed at {gap.procedure} {gap.pc} ({gap.reason})")

private def projections (path : System.FilePath) : IO Unit := do
  let source ← Vive.Compiler.load path
  for (name,wanted) in [("shared",1),("adjacent",2),("delegated",2),("mutable",0),("escaped",0),("observed",0),
                        ("shared_twice",1),("observed_after_read",0),("sibling",0),("joined",0),("fields",0)] do
    let graph ← IO.ofExcept (lowerKeys source name)
    let q ← IO.ofExcept (graph.procedure name)
    let kept := Optimizer.retainedInputs graph
    let p ← IO.ofExcept (Optimizer.rewriteThrough q kept (EffectPlan.build graph kept {}) {} .borrows)
    let redirected := q.code.toList.zip p.code.toList |>.countP fun
      | (.step (.borrow _ a _) .., .step (.borrow _ b _) ..) => a != b
      | _ => false
    unless redirected == wanted do throw (IO.userError s!"redirected {redirected} snapshot loans in {name}")
    if redirected > 0 then certified graph name

  -- Host admission separates fixed from current. The loop overwrites the
  -- comparison temporary, but fixed.x stays constant on both call exits.
  let name := "repeated_field"
  let graph ← IO.ofExcept (lowerKeys source name)
  let compiled ← IO.ofExcept (Vive.Compiler.Optimization.beforeLayout graph name)
  let q ← IO.ofExcept (compiled.graph.procedure name)
  let reads := q.code.toList.countP (· matches .step (.scalar _ (.project 0 ⟨true,[0]⟩)) ..)
  unless reads == 1 do throw (IO.userError "reloaded the selected field after the call")
  let .ok _ := Vive.Compiler.Optimization.inspectGraph graph compiled.graph name
    | throw (IO.userError "unproved field equality after replacing the comparison temporary")

open Vive.Compiler.Optimization in
private def arrayTaps (path : System.FilePath) : IO Unit := do
  let name := "paired_taps"
  let graph ← IO.ofExcept (lowerKeys (← Vive.Compiler.load path) name)
  let target ← IO.ofExcept (beforeLayout graph name)
  let p ← IO.ofExcept (graph.procedure name)
  let q ← IO.ofExcept (target.graph.procedure name)
  let inspect := fun (proc : CheckedProc) =>
    inspectGraph graph {target.graph with procs := [proc]} name (picks := selectedChoices target)
  let .ok _ := inspect q | throw (IO.userError "unproved scalar taps across the loop")
  -- Swap the scale cells. Both destinations are still initialized before the loop.
  let writes := p.code.toList.zipIdx.filterMap fun (i,pc) =>
    match i,q.code[pc]! with
    | .step (.exchange ..) ..,.step (.scalar d (.copy src)) y n => some (pc,d,src,y,n)
    | _,_ => none
  let (first,x,a,y,n) :: (second,z,b,v,w) :: _ := writes
    | throw (IO.userError "missing scalar replacements for the scale array")
  let bad := (q.code.set! first (.step (.scalar z (.copy a)) y n)).set! second (.step (.scalar x (.copy b)) v w)
  if let .ok _ := inspect (q.withCode bad) then throw (IO.userError "accepted swapped array cells")

  let aliases ← IO.ofExcept (Vive.Compiler.fromSource "fn next_value(x:f32):f32 => x + 1.0
pub fn copied_sample(x:f32):f32
  cells:f32[3] := ..0
  cells[0] = x
  cells[1] = next_value(x)?
  return cells[0] + cells[1] + cells[2] + cells[0]

pub fn copied_word(x n:word):word
  cells:word[3] := ..0
  cells[0] = x
  cells[2] = x
  for i in ..n
    cells[1] = cells[1] +% x
  return cells[1] +% cells[0] +% cells[0]")
  for root in ["copied_sample","copied_word"] do
    certified (← IO.ofExcept (lowerKeys aliases root)) root

open Vive.Compiler.Optimization in
private def collections (dir : System.FilePath) : IO Unit := do
  for file in ["vector.vive","map.vive"] do
    let src ← Vive.Compiler.load (dir / file)
    let g ← IO.ofExcept (lowerKeys src "main")
    let out ← IO.ofExcept (beforeLayout g "main")
    let accepted := fun q => (Banks.inspect g q "main" (selectedChoices out)).isSome
    unless accepted out.graph do throw (IO.userError s!"unproved scheduled allocation in {file}")
    let bigger := out.graph.procs.map fun p => p.withCode (p.code.map fun
      | .step (.alloc d (.lit count)) y n => .step (.alloc d (.lit (count + 1))) y n
      | i => i)
    if accepted {out.graph with procs := bigger} then
      throw (IO.userError s!"accepted a different allocation size in {file}")

private def importCalls (graph : Checked) (name : String) : Checked :=
  let sources := Optimizer.ImportBody.Sources.build graph (Std.HashMap.ofList <| graph.procs.map fun q => (q.decl.name,q))
  let procs := graph.procs.map fun q => if q.decl.name == name then (Optimizer.ImportBody.atCalls sources q).1 else q
  {graph with procs}

private def predicates (source : Checked) : IO Unit := do
  let sizes ← IO.ofExcept (Vive.Compiler.fromSource "fn power(size:word)
  mask := size -% 1
  guard size != 0 && (size & mask) == 0
pub fn sizes()
  power(4)?
  if try power(3) fail")
  certified (← IO.ofExcept (lowerKeys sizes "sizes")) "sizes"
  let pair := "paired_headers"
  let g ← IO.ofExcept <| lowerKeys source pair
  let q ← IO.ofExcept <| (importCalls g pair).procedure pair
  let remaining := q.code.toList.filterMap fun
    | .step (.call _ _ (view :: _) _) .. => some (Check.slotAt q.decl view).name
    | _ => none
  unless remaining == ["b"] do throw (IO.userError "only the first header read has a proved extent")
  let name := "writable_width"
  let graph ← IO.ofExcept <| lowerKeys source name
  let imported := importCalls graph name
  let compiled ← IO.ofExcept (Optimizer.run imported name)
  let .ok _ := Vive.Compiler.Optimization.inspectGraph imported compiled.graph name
    | throw (IO.userError "unproved branch after a writable length query")
  unless (← IO.ofExcept <| elisions imported name) == [true] do
    throw (IO.userError "predicate on the writable root did not establish its byte extent")
  for (name,stored) in [("supplied_choice",false),("branch_choice",false),("saved_choice",true)] do
    let graph ← IO.ofExcept (lowerKeys source name)
    let compiled ← IO.ofExcept (Optimizer.run graph name)
    let proc ← IO.ofExcept (compiled.graph.procedure name)
    unless proc.code.any (· matches .step (.select ..) ..) == stored do
      throw (IO.userError s!"unexpected retained choice in {name}")
    let .ok _ := Vive.Compiler.Optimization.inspectGraph graph compiled.graph name
      | throw (IO.userError s!"unproved branch after literal choice in {name}")

private def signedLanes : IO Unit := do
  let checked ← IO.ofExcept (Vive.Compiler.fromSource "domain Delta = i8
fn total(x:Delta):word
  return lane.reduce_add(x.bits,8)
pub fn main():word
  return total(Delta(-7))?")
  certified checked "main"
  let plan ← IO.ofExcept (Vive.Compiler.Optimization.beforeLayout checked "main")
  let body ← IO.ofExcept (plan.graph.procedure "total")
  unless body.code.any (· matches .step (.set _ (.lit 2034)) ..) do
    throw (IO.userError "expected the sum of 249 and seven sign-extension bytes")

def BoundsTests.decisions (path : String) : IO Unit := do
  signedLanes
  projections ((System.FilePath.mk path).withFileName "snapshots.vive")
  arrayTaps ((System.FilePath.mk path).withFileName "../typed_lanes/maps.vive")
  collections ((System.FilePath.mk path).withFileName "../../../bench/collections")
  let files ← Vive.Source.load path
  let source ← Vive.Compiler.checkFiles files
  let resolve := Vive.Compiler.Entries.inspectFile source files files.texts.head!.1
  predicates source
  for name in ["stored_member", "reloaded_copy", "stored_zero", "retained_refusal"] do
    certified (← IO.ofExcept (lowerKeys source name)) name
  for (name,wanted) in [("kept",[true]), ("retained",[true]), ("changed",[false]), ("joined",[false,false]),
                        ("ordered_reads",[true,false]), ("interval_reads",[false,true]),
                        ("widths",[false,true,true,false]), ("owner_reads",[false,true]), ("move_reads",[false,false]), ("record_margin",[false,true]),
                        ("record_field",[true,true,true]), ("record_copy_join",[true]), ("record_mixed_join",[false]), ("copied_call",[false,false]), ("chained_field",[true]), ("reused_extent",[true]), ("repainted",[true,true]), ("register_guard",[true]), ("weakening_loop",[false]),
                        ("read_field",[true]), ("read_sized",[true]), ("rebound_window",[true,false])] do
    let decisions ← IO.ofExcept (resolve name >>= bounds source)
    unless decisions == wanted do throw (IO.userError s!"{name}: {decisions}, expected {wanted}")
  let painted ← IO.ofExcept (lowerKeys source "repainted" >>= (Optimizer.run · "repainted"))
  let entry ← IO.ofExcept (painted.graph.procedure "repainted")
  for status in [0,1] do
    let args : Reference.Slots := #[some (.word 37),some (.word status),none]
    let (stop,_) ← IO.ofExcept (Reference.Scheduler.callable painted.graph entry args {} 1000 {})
    let .returned true slots := stop | throw (IO.userError "repainted refused")
    unless (Reference.readArg slots (.reg 2)).toOption == some 88 do
      throw (IO.userError "forwarded the previous cell across a writing call")
  for name in ["selected_copies", "joined_literals"] do
    let graph ← IO.ofExcept (lowerKeys source name)
    let compiled ← IO.ofExcept (Optimizer.run graph name)
    let some worker := compiled.procedures.find? (·.proc.decl.name == name) | throw (IO.userError name)
    let compares := worker.proc.code.filter fun i => i matches .step (.cmp ..) ..
    unless compares.size == 1 do throw (IO.userError s!"{name}: joined equal words still compared")
  for name in ["scale_edge", "scale_bits", "scale_cast"] do
    let graph ← IO.ofExcept (lowerKeys source name)
    let compiled ← IO.ofExcept (Optimizer.run graph name)
    let scale ← IO.ofExcept (compiled.graph.procedure name)
    unless scale.code.any (· matches .step (.set _ (.lit 0)) ..) &&
        (scale.code.filter (· matches .step (.bin .mulHi ..) ..)).size == 1 do
      throw (IO.userError s!"{name} must still compute the high word outside the bound")
    let .ok _ := Vive.Compiler.Optimization.inspectGraph graph compiled.graph name
      | throw (IO.userError s!"unproved high word in {name}")
  let graph ← IO.ofExcept (lowerKeys source "header_field")
  let compiled ← IO.ofExcept (Optimizer.run graph "header_field")
  let some header := compiled.procedures.find? (·.proc.decl.name == "header_field") | throw (IO.userError "header")
  let physical := header.proc.code.toList.zipIdx.filterMap fun (_,pc) =>
    header.bitDemand.windows[pc]?.map fun w => (w.offset,w.layout,w.shift)
  unless physical == [(1,.u16le,8),(5,.u16be,8)] do
    throw (IO.userError s!"endian field footprints {repr physical}")
  let paired ← IO.ofExcept (lowerKeys source "join_tags" >>= (Optimizer.run · "join_tags"))
  let some worker := paired.procedures.find? (fun w => BitDemand.hasWide w.proc)
    | throw (IO.userError "missing tag reads")
  let widths := worker.bitDemand.windows.toList.map fun (pc,f) => (worker.readField pc f.logical).layout.bytes
  unless widths == [4,4] do throw (IO.userError "strided reads in a pair of contiguous fields")
  -- A split payload needs three or six significant bytes. Select a
  -- native-sized physical field within the original logical read.
  let field := fun logical need =>
    let w := (BitDemand.window? logical need).getD (.full logical)
    (w.offset, w.layout, w.shift)
  unless field .u32le 0x00ff00ff == (0,.u32le,0) &&
      field .u64be 0xffffff0000000000 == (0,.u32be,32) &&
      field .u64le 0x0000ffffffffffff == (0,.u64le,0) do
    throw (IO.userError "split payload load width")
  for name in ["borrowed_header","borrowed_call"] do
    let borrowed ← IO.ofExcept (lowerKeys source name >>= (Optimizer.run · name))
    let some reader := borrowed.procedures.find? (fun w => BitDemand.hasWide w.proc) | throw (IO.userError name)
    unless reader.bitDemand.windows.toList.map (fun (_,w) => (w.offset,w.layout.bytes)) == [(5,2)] do
      throw (IO.userError s!"{name}: lost the two-byte demand through the borrow")
  let name := "borrowed_result"
  let compiled ← IO.ofExcept (lowerKeys source name >>= (Optimizer.run · name))
  let proc ← IO.ofExcept (compiled.graph.procedure name)
  for (mode,expected) in [(0,some 0x0102030405060708),(1,some 1),(2,none)] do
    let args : Reference.Slots := #[some (.byteView ⟨0,0,8⟩),some (.word 0),some (.word mode),none]
    let (stop,_) ← IO.ofExcept (Reference.Scheduler.callable compiled.graph proc args {} 1000
      {regions := #[⟨#[1,2,3,4,5,6,7,8]⟩]})
    let .returned ok slots := stop | throw (IO.userError s!"optimized returned loan faulted on {mode}")
    unless ok == expected.isSome && (Reference.readArg slots (.reg 3)).toOption == expected do
      throw (IO.userError s!"optimized returned loan on mode {mode}")
  for (root,narrow) in [("header_through_calls",true),("header_full_exit",false)] do
    let graph ← IO.ofExcept (lowerKeys source root)
    let compiled ← IO.ofExcept (Optimizer.run graph root)
    let some reader := compiled.procedures.find? (fun w => BitDemand.hasWide w.proc) | throw (IO.userError root)
    let windows := reader.bitDemand.windows.toList.map (fun (_,w) => (w.offset,w.layout.bytes))
    unless windows == (if narrow then [(5,2)] else []) do
      throw (IO.userError s!"{root}: helper physical windows {repr windows}")
  let some p := source.findProc? "word_distance" | throw (IO.userError "word_distance")
  let some pc := p.code.findIdx? (fun i => i matches .ret true) | throw (IO.userError "missing return")
  let q : GapPlan.Demand := ⟨pc,.word 1,.word 0,4⟩
  let gaps := GapPlan.analyze p #[q]
  unless gaps.proveGap pc q.high q.low q.width do throw (IO.userError "scalar difference at return")

  -- Independent views and repeated measurements of one extent can each
  -- outgrow a joint projection. The trailing unguarded read still needs a check.
  let names := (List.range 40).map fun i => s!"v{i}"
  for reads in [names.map (·,"n"), names.map ("input",·)] do
    let views := (reads.map Prod.fst).eraseDups.map (· ++ ":bytes")
    let words := (reads.map Prod.snd).eraseDups.map (· ++ ":word")
    let guarded := reads.flatMap fun (v,n) => [s!"bytes.len {n} {v}", s!"le 4 {n} ?",
      s!"bytes.load x {v} 3 ?", "add sum sum x"]
    let many := String.intercalate "\n" ([s!"proc many in {String.intercalate " " views} tail:bytes out?:word ok = out err =",
      s!"locals {String.intercalate " " words} sum:word x:word", "set sum 0"] ++ guarded ++
      ["bytes.load x tail 3 ?", "add out sum x","return ok","end"])
    let source ← IO.ofExcept (Vive.Compiler.fromSource many)
    let decisions ← IO.ofExcept (bounds source "many")
    unless decisions == List.replicate reads.length true ++ [false] do throw (IO.userError "lost a view bound")

  -- Several slices track the same endpoint. A new site must keep its
  -- strongest answer, even when requested with a smaller width.
  let formals := String.intercalate " " (names.map (· ++ ":word"))
  let source ← IO.ofExcept (Vive.Compiler.fromSource
    s!"proc cuts in x:word {formals} ok = err =\nle 4 x ?\nle 8 x ?\nreturn ok\nend")
  let some p := source.findProc? "cuts" | throw (IO.userError "cuts")
  let gaps := GapPlan.analyze p ((Array.range names.length).map fun i => ⟨0,.word 0,.word (i+1),1⟩)
  let cuts := gaps.atSites #[⟨0,.word 0,.zero,4⟩,⟨2,.word 0,.zero,2⟩]
  unless !cuts.proveGap 0 (.word 0) .zero 4 && cuts.proveGap 1 (.word 0) .zero 4 &&
      cuts.proveGap 2 (.word 0) .zero 8 && !cuts.proveGap 2 (.word 0) .zero 9 do
    throw (IO.userError "inconsistent batched bounds")

  -- The projection for x alone fills before it reaches y. The other
  -- projection keeps y and can establish 4 ≤ y < x at the same site.
  let guards := String.join (names.map fun n => s!"le {n} x ?\n")
  let g ← IO.ofExcept (Vive.Compiler.fromSource
    s!"proc overlap in x:word y:word {formals} ok = err =\nle 4 y ?\nlt y x ?\n{guards}return ok\nend")
  let p ← IO.ofExcept (g.procedure "overlap")
  let some pc := p.code.findIdx? (· matches .ret true) | throw (IO.userError "missing overlap return")
  let plan := GapPlan.analyze p #[⟨pc,.word 0,.zero,1⟩,⟨pc,.word 0,.word 1,1⟩]
  unless plan.proveGap pc (.word 0) .zero 5 && !plan.proveGap pc (.word 0) .zero 6 do
    throw (IO.userError "lost the stronger bound from an overlapping slice")

  -- A later guard can establish a width absent from every initial site.
  -- Without one, the implicit zero-width bound still holds.
  for size in [0,1,8] do
    let g ← IO.ofExcept (Vive.Compiler.fromSource
      s!"proc late in src:bytes {formals} ok = err =\nlocals n:word\nbytes.len n src\nle {size} n ?\nreturn ok\nend")
    let p ← IO.ofExcept (g.procedure "late")
    let uses := (Array.range names.length).map fun i => GapPlan.Demand.indexed 0 0 (.reg (i+1)) 1
    -- Refuting a wide request at this site must still allow a narrower replay.
    let uses := if size == 1 then uses.push (.indexed 2 0 (.lit 0) 2) else uses
    let plan := GapPlan.analyze p uses
    let after := plan.atSites #[.indexed 2 0 (.lit 0) 1]
    unless after.proveGap 2 (.extent 0) .zero size && !after.proveGap 2 (.extent 0) .zero (size+1) do
      throw (IO.userError s!"wrong extent after guarding {size} bytes")
