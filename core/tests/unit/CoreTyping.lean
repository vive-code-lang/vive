-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Typing

open Vive.Core

#guard (Vive.Compiler.fromSource "pub/* π */proc probe in out?:word ok = out err =
  set out 7 // the only successful result
  return ok
end").isOk

private def embeddedImport : Result Bool := do
  let raw := [("root.vive","pub/* β */import sibling (add)\npub fn run():word => add(6)?"),
              ("sibling.vive","pub fn add(a:word):word => a +% 1")]
  let fs ← Vive.Source.Files.embedded raw
  let checked ← Vive.Compiler.fromFiles fs
  return fs.sourceTexts == raw && (checked.findProc? "run").isSome

#guard embeddedImport.toOption == some true

private def closingFragment : Result Bool := do
  let defs ← Vive.Surface.Frame.declarationFamilies "provider" "pub fragment Answer x\n  return x\n"
  let text := "pub fn run():word\n  /*\n*/expand Answer 7\n"
  let some body ← Vive.Surface.Frame.expandFamilies "client" text defs | return false
  return (Vive.Compiler.fromSource body.source).isOk

#guard closingFragment.toOption == some true

/-- A forged restoration freed the materialized region before the read.
    Both operands were live, so occupancy alone admitted this program. -/
private def forgedRestoration : Bool := Id.run do
  let .ok src := Vive.Source.parse "proc probe in a:word result?:word ok = result err =
  locals view:mutbytes data:buffer<u8> item:u8
  u8.from_word item a ?
  buffer.init data 1 ?
  buffer.put data item -> ready failed
ready:
  set result 1
  set result 2
  bytes.read result view 0 u8 -> finish failed
finish:
  drop data
  return ok
failed:
  fault
end" | return false
  let inject (p : Program) := {p with procs := p.procs.map fun d =>
    {d with body := d.body.map fun line =>
      match line.words with
      | ["set","result","1"] => {line with content := ["lend octets","view","data"]}
      | ["set","result","2"] => {line with content := ["return octets","view","data"]}
      | _ => line}}
  return !(Vive.Compiler.check [src] (pure ∘ inject)).isOk

#guard forgedRestoration

/-- A configured tag table used to admit an injection with its two
    scoped operands reversed, losing both declared dependencies. -/
private def forgedPair : Bool :=
  let source := "opaque record Position anchored word offset:word
opaque variant Pair paired left right = Both left:Position right:Position
proc subject in a:ref<word> b:ref<word> x:Position@a y:Position@b ok a b err =
  locals pair:Pair@a&b
  inject pair Both y x
  drop pair
  return ok
end"
  let configure (p : Program) := {p with records := p.records.map fun r =>
    if r.pairedFields.isSome then {r with pairedFields := some ("Both.left","Both.right")} else r}
  match Vive.Compiler.fromFiles {texts := [("pair.vive",source)]} (pure ∘ configure) with
  | .error why => (why.splitOn "only an ordinary record can pair position fields").length > 1
  | .ok _ => false

#guard forgedPair

/-- Callback metadata used to hide the first assembly operand from
    admission, allowing an owner in the native register frame. -/
private def assemblyOperand : Bool :=
  let src := "asm proc kernel in x:owner ok x err x
  target x86_64
  | nop
end
proc callback in - ok - err -
  return ok
end"
  let configure (p : Program) := {p with procs := p.procs.map fun d =>
    if d.name == "kernel" then {d with callback := some ("callback",[])} else d}
  !(Vive.Compiler.fromFiles {texts := [("kernel.vive",src)]} (pure ∘ configure)).isOk

#guard assemblyOperand

/-- A recursive component preserves its argument on refusal. A write
    before success invalidates the promise for both callers on that exit. -/
private def retained : Bool := Id.run do
  let call := fun name => (.step (.call name [] [0] []) 1 2 : Instr)
  let lookup : CallFrame.Bodies
    | "left" => some #[call "right", .ret true, .ret false]
    | "right" => some #[.step (.cmp .eq (.reg 0) (.lit 0)) 1 3, .step (.set 0 (.lit 1)) 4 4,
                         .ret false, .step (.call "left" [] [0] []) 4 2, .ret true]
    | _ => none
  let plan := CallFrame.inferFrom lookup [("left",0)]
  return ["left","right"].all fun name =>
    plan.contains (name,0,false) && !plan.contains (name,0,true)

#guard retained

/-- A literal byte conversion cannot reach the table mutation on
    refusal. Its caller can still insert into the known vacant slot. -/
private def preservedTable : Result Bool := do
  let p ← Vive.Compiler.fromSource "proc inspect in cells:slots<word> ok = err =
  locals byte:u8 item:word
  u8.from_word byte 1 -> done take
take:
  slots.take cells 0 item -> done done
done:
  return ok
end
proc main in cells?:slots<word> ok cells err -
  locals item:word
  slots.init cells 1 ?
  call inspect cells ?
  set item 3
  slots.put cells 0 item ?
  return ok
end"
  let (graph,_) ← p.prepareRoots "main"
  return (Typing.certify graph "main").isOk

#guard preservedTable.toOption == some true

/-- At the join, each window can depend on the other. Both
    paths still identify the same lender when the local group ends. -/
private def nestedWindows : Result Bool := do
  let p ← Vive.Compiler.fromSource "proc main in bit:word base:bytes other:mutbytes result?:bytes@base|other ok = result err =
  locals a:bytes b:bytes x:word y:word
  eq bit 0 -> left right
left:
  bytes.window a base 0 1 ?
  bytes.window b a 0 1 ?
  bytes.window result b 0 1 -> read bad
right:
  bytes.window b base 0 1 ?
  bytes.window a b 0 1 ?
  bytes.window result a 0 1 -> read bad
read:
  bytes.read x a 0 u8 -> next next
next:
  bytes.read y b 0 u8 -> done done
done:
  bytes.write other 0 u8 5 -> return return
return:
  return ok
bad:
  return err
end"
  let (g,_) ← p.prepareRoots "main"
  return (Typing.certify g "main").isOk

#guard nestedWindows.toOption == some true

-- An in-place unpack vacates the aggregate slot while a reader of its
-- storage can survive. Taking another element into that slot needs
-- the ordinary write permission as well as a vacant destination.
private def replaceBorrowed := "opaque record Box x:word
proc main in result?:word ok = result err =
  locals p:Box item:Box z:word f:ref<Box> t:ref<word> buf:buffer<Box>
  buffer.init buf 1 ?
  set z 99
  pack item z
  buffer.put buf item else unpushed
  set z 42
  pack p z
  ref.local f p
  unpack p p.x
  buffer.take buf p else bad
  ref.field t f x
  ref.word result t
  drop p
  drop buf
  return ok
unpushed:
  drop item
bad:
  drop buf
  return err
end"

#guard match Vive.Compiler.fromSource replaceBorrowed with
  | .error reason => (reason.splitOn "'p' has a live read span or reference").length > 1
  | .ok _ => false

-- Both views retain the same backing. Only b prevents editing second.
private def childOverlap := "proc edit_children in first:mutslice<word> second:mutslice<word> ok = err =
  locals a:slice<word> b:slice<word>
  slice.view a first ?
  slice.view b second ?
  slice.swap second 0 1 ?
  drop b
  drop a
  return ok
end"

#guard match Vive.Compiler.fromSource childOverlap with
  | .error reason => (reason.splitOn "'second' has a live read span or reference. Finish using 'b'").length > 1
  | .ok _ => false

-- Authored slots can already occupy several successive worker namespaces.
private def shiftedChild := "proc shifted in part:mutslice<word> vive_exclusive_0_root:word result?:word ok = result err =
  locals vive_exclusive_1_first:word
  slice.len vive_exclusive_1_first part
  add result vive_exclusive_1_first vive_exclusive_0_root
  return ok
end"

#guard (Vive.Compiler.fromSource shiftedChild).isOk

-- A propagated refusal checks the source procedure's exit at the failing label.
private def childRefusal := "proc guarded in part:mutslice<word> held:owner ok part held err part
test: eq 0 1 ?
  return ok
end"

#guard match Vive.Compiler.fromSource childRefusal with
  | .error reason =>
    (reason.splitOn "'held' must be vacant when '?' returns err from procedure 'guarded' (guarded/test:").length > 1
  | .ok _ => false

-- Reified field slots can have different names for one address.
-- A loan through either name protects the same storage.
private def sharedField (source : String) : Result Checked := do
  let loaded ← Vive.Frontend.declarations [← Vive.Source.parse source]
  let p := loaded.program
  let place (slot : Slot) := if slot.name == "x" || slot.name == "y" then {slot with placeHome := some (0,0)} else slot
  let procs := p.procs.map fun d => {d with args := d.args.map place, locals := d.locals.map place}
  Admission.checkBindings {p with procs} true (fun unit _ _ => unit.checked)

private def heldAlias := "opaque record Box x:word
proc main in p:Box result?:word ok = result err =
  locals x:word y:word f:ref<word>
  set x 52
  ref.local f x
  set y 33
  ref.word result f
  return ok
end"

#guard match sharedField heldAlias with
  | .error e => (e.splitOn "'y' overlaps a live loan of 'x'").length > 1
  | .ok _ => false

-- The copy into x reads z. SSA must preserve that permission when
-- y already occupies x’s physical home.
private def renamedAlias := "opaque record Box x:f64
proc main in p:Box y:f64 out?:f64 ok = out err =
  locals x:f64 z:f64
  dup z y
  dup x z
  dup out x
  return ok
end"

#guard (sharedField renamedAlias).toOption.any fun g => (Typing.certify g "main").isOk

private def loop := "proc loop in n:word ok = err =
  locals scratch:word
  set scratch 7
again:
  eq n 0 -> done take
take:
  clear scratch
  set n 0
  jump again
done:
  return ok
end"

/-- A delayed success after a loop back edge must not restore a stale
    definite-live fact. The same annotations must reject a newly inserted read. -/
private def delayedSuccess : Bool := Id.run do
  let .ok graph := Vive.Compiler.fromSource loop | return false
  let .ok witness := Typing.certify graph "loop" | return false
  let some q := graph.findProc? "loop" | return false
  let pc := q.code.size - 1
  if q.occupiedAt pc 1 then return false
  let changed := q.code.set! pc (.step (.set 0 (.reg 1)) pc pc)
  let altered := {q with graph := SSA.build q.decl changed {}}
  let changed := {graph with procs := [altered]}
  return !(Typing.check changed "loop" witness.val).isOk &&
    !(Typing.reconstruct changed "loop" witness.val.plan).isOk

#guard delayedSuccess

private def deadPut := "proc main in out?:word ok out err -
  locals cells:slots<word> item:word temp:word q:word r:word
  slots.init cells 1 ?
  set item 7
  divmod q r item 1 else impossible
put:
  slots.put cells 0 item else done
  set temp 5
done:
  drop cells
  set out 0
  return ok
impossible:
  slots.put cells 0 item -> put put
end"

/- The literal divisor makes the second put unreachable. The first put
    therefore fills a vacant cell on every path, and temp is initialized. -/
#guard ((Vive.Compiler.fromSource deadPut).toOption.any (fun p => (Typing.certify p "main").isOk))

private def keyPlaces := "proc main in n:word out?:word ok n out err n
  locals copy:word loan:ref<word> hash:word ord:word temp:word
  set copy n
  borrow.place loan n
  value.hash hash copy
  value.cmp ord copy hash
  dup out loan
  value.eq n copy else done
  set temp 7
done:
  return ok
end"

/- Key workers take the available copy while the original is borrowed.
   Equality between these two homes retains both declared outcomes. -/
private def keysAvailable : Bool := Id.run do
  let .ok p := Vive.Compiler.fromSource keyPlaces | return false
  let .ok (selected,_) := p.prepareRoots "main" | return false
  return (Typing.certify p "main").isOk && (Typing.certify selected "main").isOk

#guard keysAvailable

private def refs := "proc first<T> in a:ref<T> b:ref<T> result?:ref<T>@a ok = result err =
  borrow.place result a
  return ok
end
proc forward<T> in a:ref<T> b:ref<T> result?:ref<T>@a ok = result err =
  call first<T> a b result ?
  return ok
end"

/-- The two bindings have identical types and exit bits. Only the loan
    origin distinguishes the good call from its swapped counterpart. -/
private def swappedParents : Bool := Id.run do
  let .ok graph := Vive.Compiler.fromSource refs | return false
  let .ok cert := Typing.certify graph "forward" | return false
  let some caller := graph.findProc? "forward" | return false
  let some (.step (.call n ts [a,b,c] []) y z) := (caller.code[0]? : Option Instr) | return false
  let code := caller.code.set! 0 (.step (.call n ts [b,a,c] []) y z)
  let altered := {caller with graph := SSA.build caller.decl code (SSA.signatures (graph.procs.map (·.decl)))}
  let procs := graph.procs.map fun q => if q.decl.name == "forward" then altered else q
  return !(Typing.check {graph with procs} "forward" cert.val).isOk

#guard swappedParents

-- A cycle cannot justify its own missing parent. An explicit second root
-- breaks that cycle and justifies both alternatives.
private def loans : Array SlotState := #[.live,.alternatives 0 2 [],.borrowed 1,.borrowed 1]
#guard !CoveredBy.check (fun _ => true) loans [0] 3
#guard CoveredBy.check (fun _ => true) loans [0,2] 3

private def choose := "proc choose<T> in flag:word a:ref<T> b:ref<T> value?:T ok = value err =
  locals selected:ref<T>
  eq flag 0 -> left right
left:
  borrow.place selected a
  jump use
right:
  borrow.place selected b
use:
  dup value selected
  return ok
end"

/-- Both arms end at the same projection. Implicit inference must
    protect both possible parents until the reference expires. -/
private def joinedParents : Bool := Id.run do
  let .ok graph := Vive.Compiler.fromSource choose | return false
  let .ok proof := Typing.certify graph "choose" | return false
  let some q := graph.findProc? "choose" | return false
  let some pc := q.code.findIdx? (fun i => i matches .step (.scalar _ (.project ..)) ..) | return false
  let some s := proof.val.point "choose" pc | return false
  return s.frame[4]?.map (·.parents) == some [1,2]

#guard joinedParents

private def closeBoth := "import std.channel
proc finish in flag:word @tx ok flag:word err flag:word
  eq flag 0 -> left right
left:
  channel.close-tx
  jump done
right:
  channel.close-tx
done:
  return ok
end"

/-- Bypassing one close leaves the data slots unchanged but makes it
    impossible to assign protocol grants to the shared return. -/
private def incompatibleGrants : Bool := Id.run do
  let .ok graph := Vive.Compiler.fromSource closeBoth | return false
  let .ok proof := Typing.certify graph "finish" | return false
  let some q := graph.findProc? "finish" | return false
  let some pc := q.code.findIdx? (fun i => i matches .step (.protocol _) ..) | return false
  let some (.step _ dst _) := q.code[pc]? | return false
  let broken := {q with graph := SSA.build q.decl (q.code.set! pc (.jump dst)) {}}
  let grants := Typing.Authority.infer graph broken proof.val.faulty
  return !decide (Typing.Protocols graph broken grants.val proof.val.faulty) &&
    !(Typing.certify {graph with procs := [broken]} "finish").isOk

#guard incompatibleGrants

/-- Explicit weakening cannot make the inferred table agree with an
    altered mask when every path established a definite value. -/
private def changedMask : Bool := Id.run do
  let locals := String.intercalate " " ((List.range 64).map fun i => s!"tmp{i}:word")
  let source := s!"proc scratch in v:word ok = err =\n  locals {locals} y:word\n  set y 7\n  return ok\nend"
  let .ok p := Vive.Compiler.fromSource source | return false
  let some q := p.findProc? "scratch" | return false
  let .ok cert := Typing.certify p "scratch" | return false
  let pc := q.code.size - 1
  let some states := cert.val.frames["scratch"]? | return false
  let some old := cert.val.point "scratch" pc | return false
  let weakened := states.set! pc (some {old with frame := old.frame.set! 65 .maybeScalar})
  let n := {cert.val with frames := cert.val.frames.insert "scratch" weakened}
  let altered := {q with occupancy := q.occupancy.modify pc (fun s => s.set 65 false)}
  let graph := {p with procs := [altered]}
  let .ok rebuilt := Typing.reconstruct graph "scratch" cert.val.plan | return false
  let some recovered := rebuilt.graph.findProc? "scratch" | return false
  return recovered.occupiedAt pc 65 && (Typing.check graph "scratch" n).isOk &&
    !(Typing.certify graph "scratch").isOk

#guard changedMask

private def tree : String := "record Tree<T> branches:slots<Tree<T>> value:T
proc retire<T> in a:Tree<T> ok - err -
  drop a
  return ok
end"

/-- The same recursive ownership cycle is finite when it forwards T
    and unbounded when each traversal wraps T in another cell. -/
private def recursivePermissions : Except String Bool := do
  let graph ← Vive.Compiler.fromSource tree
  let bare := Typing.Masks.mark graph (fun _ => (#[],.explicit #[]))
  let cert ← (Typing.reconstruct bare "retire" {}).mapError (·.reason)
  let some q := cert.graph.findProc? "retire" | return false
  let updated := graph.records.map fun r => {r with fields := r.fields.map fun f =>
    if f.name == "branches" then {f with ty := .slots (.named "Tree" [.cell (.var "T")])} else f}
  let altered := {graph with records := updated}
  return q.unwindAt 0 == [0] && cert.notes.permissions.contains (.dispose,.var "T") &&
    !(Typing.certify altered "retire").isOk

#guard recursivePermissions.toOption == some true

/-- A generic call forces rechecking of the staged result. The
    selected entry must publish its result under its source name. -/
private def stagedName : Result Bool := do
  let p ← Vive.Compiler.fromSource "proc pass<T> in x:T ok x err x
  return ok
end
proc root in x:word answer?:word ok x answer err x
  stage results
  call pass<word> x ?
  set answer x
  return ok
end"
  let (selected,_) ← p.prepareRoots "root"
  return (← selected.procedure "root").decl.yes.contains "answer"

#guard stagedName.toOption == some true

/-- Method dispatch copies each bound into a private input. The loan
    for the left slice must still permit mutation of the right slice. -/
private def disjointMethod : Result Bool := do
  let p ← Vive.Compiler.fromSource "method visit_siblings<T> in left:mutslice<T> right:mutslice<T> ok = err =

proc view_and_swap in left:mutslice<word> right:mutslice<word> ok = err =
  locals view:slice<word>
  slice.view view left ?
  slice.swap right 0 0 else refused
  drop view
  return ok
refused:
  drop view
  return err
end
bind visit_siblings<word> view_and_swap

proc main in root:buffer<word> cut:word ok = err =
  split.call visit_siblings<word> root cut ?
  return ok
end"
  let (g,_) ← p.prepareRoots "main"
  return (Typing.certify g "main").isOk

#guard disjointMethod.toOption == some true

/-- Lowering signed comparison introduces a worker that extracts the
    operand bits into words. It must keep the signed source width. -/
private def keyBits : Bool := Id.run do
  let source := "proc rank in a:i32 b:i32 out?:word ok = out err =\n  value.cmp out a b\n  return ok\nend"
  let .ok p := Vive.Compiler.fromSource source | return false
  unless (Typing.certify p "rank").isOk do return false
  let .ok (selected,_) := p.prepareRoots "rank" | return false
  let .ok cert := Typing.certify selected "rank" | return false
  for q in selected.procs do
    for ins in q.code do
      if let .step (.scalar out (.integer op a b)) .. := ins then
        if op.fn == .bits then
          let changed : Op := .scalar out (.integer {op with src := IntDomain.word.rep} a b)
          return !decide (Typing.HasOperands (Typing.env selected q.decl cert.val.plan) changed)
  return false

#guard keyBits

/-- Loan retirement must preserve the refusal edge when a concrete
    implementation can refuse, even if its generic default always succeeds. -/
private def dispatchRefusal : Bool := Id.run do
  let wrapping := "proc wrap<T> in x:T value?:word ok = value err =
  locals view:ref<T>
  ref.local view x
  call key<T> view value ?
  return ok
end
proc picked in x:word value?:word ok = value err =
  call wrap<word> x value ?
  return ok
end"
  let declining := "proc refuse in tag:ref<word> digest?:word ok = digest err =
  return err
end
bind key<word> refuse
"
  let extensible := "pub policy fn key<T>(tag:ref<T>) -> digest:word => 5\n"
  let .ok library := Vive.Compiler.fromSource (extensible ++ wrapping) | return false
  if library.withoutErr.contains "key" then return false
  let ordinary := "proc key<T> in tag:ref<T> digest?:word ok = digest err =
  set digest 5
  return ok
end
"
  for defn in [extensible,ordinary] do
    let .ok p := Vive.Compiler.fromSource (defn ++ declining ++ wrapping) | return false
    unless (Typing.certify p "picked").isOk do return false
    let .ok (selected,_) := p.prepareRoots "picked" | return false
    unless (Typing.certify selected "picked").isOk do return false
  return true

#guard dispatchRefusal

/-- Stable private names include their module origin. A float instance
    must reserve its suffix against the renamed workers of other modules. -/
private def stableFamilies (origin : String) : Bool :=
  let sibling : Proc := {
    name := "copy", origin, isPrivate := true, params := [], args := [], locals := [],
    yes := [], no := [], labels := [], location := "ordinary",
    body := #[{location := "ordinary", content := .text ["return","ok"]}] }
  let family := {sibling with origin := "family", params := ["F"], floatFamily := true}
  (Admission.prepareBindings {procs := [family,sibling]} false {} (some {}) {}).isOk

#guard stableFamilies "other"
#guard !(stableFamilies "family@f32")

/-- A same-module policy can use a private frame's representation.
    Its imported implementation must accept the actual branded slot. -/
private def methodFrame : Bool := Id.run do
  let use_ := "frame State val:word
  state ready val
end
method policy<T> in val:T ok = err =
bind policy<word> actual
proc run in %State.ready ok = err =
  call policy<word> val ?
  return ok
end
"
  let impl := "proc actual in val:word ok = err =
  return ok
end"
  let .ok same := Vive.Compiler.fromSource (use_ ++ impl) | return false
  let .ok caller := Vive.Source.parse use_ (some "caller.vive") | return false
  let .ok target := Vive.Source.parse impl (some "target.vive") | return false
  return (Typing.certify same "run").isOk && !(Vive.Compiler.check [caller,target]).isOk

#guard methodFrame

/-- A suppressed refusal can leave distinct types vacant at the
    same time. Their reads must still refer to compatible homes. -/
private def vacantHomes : Bool := Id.run do
  let .ok p := Vive.Compiler.fromSource "proc quiet in - ok - err -
  return ok
end
proc main in - ok - err -
  locals cells:slots<word> index:word mask:word
  call quiet -> done missing
missing:
  slots.mask mask cells index
done:
  return ok
end" | return false
  let some q := p.findProc? "main" | return false
  return q.code.all fun ins => match ins with
    | .step op .. => decide (Typing.HasOperands (Typing.env p q.decl {}) op)
    | _ => true

#guard vacantHomes

/-- Reified private copies have public positions for loan parents and
    one distinct name for every slot in the worker. -/
private def privatePositions : Result Bool := do
  let loan ← Vive.Compiler.fromSource "proc loan in p:ref<word> out?:ref<word>@p ok p out err p\n  return err\nend"
  let d := (← loan.procedure "loan").decl
  let local_ := {d.args.head! with name := StagedResults.workingSlot "p",live := false}
  let shifted := {d with stagedResults := ["p"],locals := [local_]}
  let run ← Vive.Compiler.fromSource "proc run in a:word b:word ok a b err a b\n  return ok\nend"
  let d := (← run.procedure "run").decl
  let args := d.args.map fun s => if s.name == "b" then {s with name := StagedResults.destination "a"} else s
  let merged := {d with stagedResults := ["a"],args,yes := ["a"],no := ["a"]}
  let result := {d with stagedResults := ["a"],args := d.args.map fun s =>
    if s.name == "a" then {s with binding := some (.value "a")} else s}
  return [shifted,merged,result].all fun proc =>
    !(Admission.prepareBindings {procs := [proc]} true {} none {}).isOk

#guard privatePositions.toOption == some true

/-- A copy permission for one specialization cannot justify another. -/
private def boxes := "record Box<T> item:T derive copy
record Numbers item:Box<word> derive copy"

#guard (Vive.Compiler.fromSource boxes).isOk
#guard match Vive.Compiler.fromSource (boxes ++ "\nrecord Owners item:Box<owner> derive copy") with
  | .error why => (why.splitOn "cannot derive copy because 'owner'").length > 1
  | .ok _ => false
