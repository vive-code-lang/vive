-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import Vive.C.RuntimeHeader
import Vive.Compiler.Service.Worker.Schedules
import Vive.C.Service.Runtime
import ViveProofs.Concurrency.Communication.Service

/-! A transaction waits for a word from a nested publisher. The
    refusal and reconciliation branches have distinct observations,
    each fixed by its configuration. In the second program sending
    and retiring the receiver race for the same FIFO. -/
open Vive.Core
open Vive.Compiler.Service.Worker (fuel)
open ViveProofs.Concurrency.Communication.Service

run_cmd do
  -- A bank pointer can be the sole parameter. An ordinary worker
  -- still needs its complete parameter list before the closing parenthesis.
  for (args,ok) in [("struct vive_row *const *banks",true),("void",true),(")void",false)] do
    let text := "static inline bool vv_rt_p_0(" ++ args ++ ") { goto L0; L0: return true; }"
    unless (Vive.C.Service.Body.Parser.family text).isSome == ok do
      throwError "wrong worker header verdict for {args}"

open Vive.Compiler.Service in
run_cmd
  let p ← IO.ofExcept (Vive.Compiler.fromSource
    "pub proc main in result?:word ok result err -\n  bytes.load result \"Z\" 0 ?\n  return ok\nend")
  let c ← IO.ofExcept (product p)
  let definitions := c.unit.definitions.map (·.replace "vv_bytes s1 =" "vv_bytes s1; vv_bytes place1 =")
  if (Worker.stock c (Worker.backend {c.unit with definitions})).isOk then
    throwError "accepted a read from the uninitialized s1"
  let definitions := definitions.map (·.replace "s1." "place1.")
  discard <| IO.ofExcept (Worker.stock c (Worker.backend {c.unit with definitions}))

open Vive.Compiler.Service in
run_cmd
  let graph ← IO.ofExcept (Vive.Compiler.fromSource "
record Entry repr C tag:i16 size:word derive copy forget
pub fn main():word
  let rows:buffer<Entry>
  buffer.repeat(rows,3,Entry(i16(-32768),66))?
  using rows
  last := rows[2]?
  guard last.tag == i16(-32768)
  return last.size - 24
")
  let c ← IO.ofExcept (product graph)
  discard <| IO.ofExcept (Worker.stock c)
  -- A signedness change preserves field offsets but invalidates the guard key.
  let declarations := c.unit.declarations.map (·.replace "int16_t field_tag" "uint16_t field_tag")
  if (Worker.stock c (Worker.backend {c.unit with declarations})).isOk then
    throwError "accepted a typedef that disagrees with its guard"

private def raceAfter (setup : String) := "import std.channel
pub proc main in packet @tx @rx ok packet:word err packet:word !{spawn}
" ++ setup ++ "
  fork offer cancel packet @tx -> offered closed
offered:
  return ok
closed:
  return err
end
proc offer in packet:word @tx ok packet:word err packet:word
  channel.send packet -> sent closed
sent:
  channel.close-tx
  return ok
closed:
  channel.close-tx
  return err
end
proc cancel in @rx ok - err -
  channel.close-rx
  return ok
end"

private def race := raceAfter "  set packet 7"

-- The first allocation rules out global failure. Reaching the race
-- would then require two distinct denials during one launch.
private def guarded := raceAfter "  locals a:owner b:owner c:owner
  set packet 7
  owner.from a 1 else done
  drop a
  owner.from b 2 else alternate
  drop b
  jump done
alternate:
  owner.from c 3 else impossible
  drop c
done:
  channel.close-tx
  channel.close-rx
  return ok
impossible:"

private def left := List.replicate 10 0
private def right := List.replicate 10 1

private def shows (s part : String) := (s.splitOn part).length > 1

private instance (s part : String) : Decidable (shows s part) := by unfold shows; infer_instance

private def Different :=
  ∃ p, Vive.Compiler.fromSource race = .ok p ∧ ∃ x : Conflict p {} left right,
    shows x.first.val "\"discarded\":[7]" ∧ shows x.second.val "\"sent\":[]"

private def witness : Result (PLift Different) :=
  match compiled : Vive.Compiler.fromSource race with
  | .error why => .error why
  | .ok p => do
    let x ← conflict p {} left right
    if hit : shows x.first.val "\"discarded\":[7]" ∧ shows x.second.val "\"sent\":[]"
      then return ⟨p,compiled,x,hit⟩
    throw "unexpected FIFO receipts"

namespace NativeBankOrder
open Vive.Compiler.Service

/-- Both arms begin without private rows. The first nested call to issue
    receives the denied identity, so the result identifies that arm. -/
private def program := "proc issue cold in result:word ok result err result
  locals data:owner
  owner.from data 11 else refused
  drop data
  set result 11
  return ok
refused:
  set result 0
  return err
end
proc forward cold in result:word ok result err result
  call issue result -> next next
next:
  add result result 1
  return ok
end
pub proc main in left?:word right?:word ok left right err left right !{spawn}
  set left 0
  set right 0
  fork forward forward left -> done done
done:
  return ok
end"

private def deny : Vive.Runtime.Service.RunOptions := {deny := some (2^63,0)}
private def first := List.replicate 30 0
private def second := List.replicate 30 1

private def words (r : Vive.C.Service.Response) := r.report.map (·.rows.map (·.word))

private abbrev Exact (c : Product p trusted opts) := ViveProofs.Concurrency.Communication.Service.Outcomes.Certificate c

private def Disagreement :=
  ∃ p, Vive.Compiler.fromSource program = .ok p ∧ ∃ c, product p = .ok c ∧
    ∃ conflict : Worker.Schedules.Conflict c deny first second,
      words conflict.first = some [some 1,some 12] ∧ words conflict.second = some [some 12,some 1] ∧
        ¬Nonempty (Worker.Schedules.Certificate c) ∧ ∃ exact_ : Exact c,
          ∀ r, exact_.forward.source.Permits deny r ↔ r = conflict.first ∨ r = conflict.second

def witness : Result (PLift Disagreement) :=
  match source : Vive.Compiler.fromSource program with
  | .error e => .error e
  | .ok p => match issued : product p with
    | .error e => .error e
    | .ok c => do
      let conflict ← Worker.Schedules.conflict c deny first second
      if hit : words conflict.first = some [some 1,some 12] ∧ words conflict.second = some [some 12,some 1]
        then
          let exact_ ← ViveProofs.Concurrency.Communication.Service.Outcomes.certify c (.pair 40) (.pair 40)
          let xs := exact_.values deny
          if h : conflict.first ∈ xs ∧ conflict.second ∈ xs ∧ ∀ r ∈ xs, r = conflict.first ∨ r = conflict.second then
            return ⟨p,source,c,issued,conflict,hit.1,hit.2,conflict.refutes,exact_,fun r => by
              rw [exact_.source]
              exact ⟨h.2.2 r,fun out => out.elim (fun a => a.symm ▸ h.1) (fun b => b.symm ▸ h.2.1)⟩⟩
          throw "unexpected set of complete source and native service responses"
      throw "unexpected nested allocation identities"

end NativeBankOrder

open Vive.Compiler.Service in
run_cmd
  for file in ["private-denial.vive", "banked-denial.vive"] do
    let src ← IO.FS.readFile ("../../core/tests/integration/linked_calls/" ++ file)
    let graph ← IO.ofExcept (Vive.Compiler.fromSource src)
    let c ← IO.ofExcept (product graph)
    discard <| IO.ofExcept (Worker.stock c)
    let defs := c.unit.definitions.map (·.replace "vv_rt_reserve_private(1)" "vv_rt_reserve_private(2)")
    if (Worker.stock c (Worker.backend {c.unit with definitions := defs})).isOk then
      throwError "accepted a reservation that changes the next denied bank"

run_cmd
  let channel ← IO.FS.readFile "../../core/runtime/channel.h"
  let txn ← IO.FS.readFile "../../core/runtime/transaction.h"
  let publication ← IO.FS.readFile "../../core/runtime/publication.h"
  let header ← IO.FS.readFile "../../core/runtime/runtime.h"
  let body ← IO.FS.readFile "../../core/runtime/runtime.c"
  let duplicate := body ++ "\nuint64_t vv_rt_reserve_private(size_t count) { return 0; }\n"
  if (Vive.C.Service.Runtime.Banking.certify ⟨header,duplicate⟩ false).isOk then
    throwError "accepted two definitions of the private range allocator"
  let owners ← Vive.C.RuntimeHeader.read "../../core/runtime"
  discard <| IO.ofExcept (Vive.C.Service.Runtime.Receipts.certify ⟨⟨header,body⟩,owners⟩)
  for mode in [false,true] do
    discard <| IO.ofExcept (Vive.C.Service.Runtime.certify ⟨channel,publication⟩ mode)
    discard <| IO.ofExcept (Vive.C.Service.Runtime.Banking.certify ⟨header,body⟩ mode)
    discard <| IO.ofExcept (Vive.C.Service.Runtime.Configuration.certify ⟨header,body⟩ mode)
    discard <| IO.ofExcept (Vive.C.Service.Runtime.Transaction.certify txn mode)

private def native (files : Vive.Source.Files) : IO Unit := do
  let p ← IO.ofExcept (Vive.Compiler.fromFiles files)
  let product ← IO.ofExcept (Vive.Compiler.Service.product p)
  discard <| IO.ofExcept (Vive.Compiler.Service.Worker.Schedules.certify product (profile := .fine))

run_cmd
  let files ← Vive.Source.load "../../core/examples/service.vive"
  discard <| IO.ofExcept (certifyFiles files)
  let recursive ← Vive.Source.load "../../core/bench/optimizer/scratch/fixtures/nested.vive"
  discard <| IO.ofExcept (certifyFiles recursive)
  discard <| IO.ofExcept witness
  let closed ← IO.ofExcept (certify (← IO.ofExcept (Vive.Compiler.fromSource guarded)))
  -- Global allocation failure closes both ends without a channel transfer.
  -- Neither the denial key nor the I/O response can affect this path.
  let rows := (Vive.Compiler.Service.Launch.observations closed.graph).values
  unless (rows.filter (fun row => !row.1.allocation)).length == 1 do
    throwError "split a launch on an unused denial or I/O option"
  native files
  native recursive
  -- This blocking fork exits on creation failure. A single refusal
  -- at its actual gate ends the parsed C process on that turn.
  let p ← IO.ofExcept (Vive.Compiler.fromFiles (← Vive.Source.load "../../core/bench/native/publication.vive"))
  let c ← IO.ofExcept (Vive.Compiler.Service.product p)
  let ok ← IO.ofExcept (Vive.Compiler.Service.Worker.Schedules.certify c (profile := .fine) (how := .either))
  let defs := (Vive.Compiler.Service.Worker.backend c.unit).defs
  let run := fun n => Vive.C.Service.Body.Scheduling.Starting.run defs {} ok.body (fun i => (i,false)) n
  unless (run ok.budget).any Vive.C.Service.Body.Scheduling.Failure.halted do
    throwError "mandatory pthread failure did not end the process"
  -- The same refusal violates a goal that excludes fatal exits.
  -- The independent order and its bound still hold.
  let noExit : Vive.C.Service.Body.Scheduling.Monitor :=
    {finish := fun s => !Vive.C.Service.Body.Scheduling.Failure.halted s}
  let (shared,history) := Vive.Compiler.Service.Worker.Schedules.inspect (c := c)
    (model := Vive.Compiler.Service.Worker.backend c.unit) ok.toImage (.request noExit id)
  unless history.isNone && (← IO.ofExcept shared).budget == ok.budget do
    throwError "a rejected history changed the independent order certificate"
  native (← Vive.Source.load "../../core/tests/integration/linked_calls/private-banks.vive")
  discard <| IO.ofExcept NativeBankOrder.witness

open Vive.C.Service.Body.Scheduling in
run_cmd
  let read := fun path (choose : Starting.Decisions) => do
    let p ← IO.ofExcept (Vive.Compiler.fromFiles (← Vive.Source.load path))
    let c ← IO.ofExcept (Vive.Compiler.Service.product p)
    let main ← IO.ofExcept (Vive.Compiler.Service.Wrapper.read c.unit c.workers true)
    let defs := (Vive.Compiler.Service.Worker.backend c.unit).defs
    let texts := (Vive.C.Service.Body.Parser.select c.unit {}).definitions
    unless ((Vive.Compiler.Service.Worker.Threads.inspection defs main.body texts).run fuel).isSome do
      throwError "missing pthread lifecycle certificate"
    let some run := Threads.read defs {} main.body.input choose 120 | throwError "missing pthread trace"
    return run
  let all := fun i => (i,true)
  -- The caller refuses and the child succeeds. Their common scope
  -- must still join the child before it takes its refusal branch.
  let (events,s) ← read "../../core/design/protocol-obligations/fork/settle.vive" all
  unless (s.1 matches .done 0 _) && (Threads.joined [] events).length == 1 &&
      events.any (fun e => match e.action with | .retire _ l r => l.code == 0 && r.code != 0 | _ => false) do
    throwError "partial arm success did not join"
  -- The outer creation succeeds and a nested required creation fails.
  -- The process exits while the first handle is still outstanding.
  let nested := "../../core/bench/optimizer/scratch/fixtures/nested.vive"
  let (baseline,_) ← read nested all
  let first := baseline.findIdx (fun e => e.action matches .create _)
  let (events,s) ← read nested (fun i => (i,i == first))
  unless Failure.halted s && (Threads.handles [] .frame events).length == 1 && (Threads.joined [] events).isEmpty do
    throwError "unexpected retirement during fatal nested creation"

-- Closing before the send refuses the offer. Closing after the send
-- leaves its payload in the discarded suffix of the raw report.
open Vive.C.Service.Body.Scheduling in
run_cmd
  let ch ← IO.FS.readFile "../../core/runtime/channel.h"
  let pub ← IO.FS.readFile "../../core/runtime/publication.h"
  let p ← IO.ofExcept (Vive.Compiler.fromSource race)
  let c ← IO.ofExcept (Vive.Compiler.Service.product p)
  let main ← IO.ofExcept (Vive.Compiler.Service.Wrapper.read c.unit c.workers true)
  let defs := (Vive.Compiler.Service.Worker.backend c.unit).defs
  unless ((Vive.Compiler.Service.Worker.Channel.inspection defs main.body).run fuel).isSome do
    throwError "missing FIFO history certificate"
  for (lane,values) in [(0,[7]),(1,[])] do
    let some s := Starting.run defs {} main.body (fun _ => (lane,true)) 20 | throwError "channel race failed"
    let r := Vive.C.Service.Runtime.Format.channel ⟨ch,pub⟩ (Messages.view s.2)
    unless r == some ⟨values,[],values⟩ do throwError "unexpected raw FIFO receipt"

-- A lost acknowledgement followed by cancellation still resolves
-- the delivered application and issues its finish receipt.
run_cmd
  let src ← Vive.Source.load "../../core/examples/defradb/transaction-pending-cancel.vive"
  let p ← IO.ofExcept (Vive.Compiler.fromFiles src)
  let c ← IO.ofExcept (Vive.Compiler.Service.product p)
  let main ← IO.ofExcept (Vive.Compiler.Service.Wrapper.read c.unit c.workers true)
  let defs := (Vive.Compiler.Service.Worker.backend c.unit).defs
  unless ((Vive.Compiler.Service.Worker.Transaction.inspection defs main.body).run fuel).isSome do
    throwError "missing transaction history certificate"
  let drive := Vive.Compiler.Service.Worker.orderAt .effect id defs
  let response ← IO.ofExcept (Vive.Compiler.Service.Worker.target drive main.body {ack := false,cancel := true} 40)
  let some r := response.bind (·.report) | throwError "missing transaction report"
  unless !r.ok && r.transaction == some ⟨1,[(17,"finish")]⟩ do
    throwError "lost acknowledgement erased a delivered application"

-- This optional launch takes a different source continuation when
-- creation fails. The paired reader covers both observed words.
run_cmd
  let files ← Vive.Source.load "../../core/spec/examples/storage-parallel.vive"
  let p ← IO.ofExcept (Vive.Compiler.fromFiles files)
  let c ← IO.ofExcept (Vive.Compiler.Service.product p)
  let paths := (Vive.Compiler.Service.Worker.Outcomes.Samples.pair 40).starts
  let cap ← IO.ofExcept (Outcomes.certify c paths paths (how := .either))
  let vals := (Outcomes.Independent.values cap {}).map (fun r => r.report.map (·.rows.map (·.word)))
  unless vals.contains (some [some 18]) && vals.contains (some [some 20]) && vals.eraseDups.length == 2 do
    throwError "incorrect result set for optional worker creation"

run_cmd
  let files ← Vive.Source.load "../../core/spec/examples/utf8-octet-search.vive"
  let p ← IO.ofExcept (Vive.Compiler.fromFiles files)
  let product ← IO.ofExcept (Vive.Compiler.Service.product p)
  discard <| IO.ofExcept (Vive.Compiler.Service.Worker.Schedules.certify product)
  let scope := embeddedPrefix "vive_octets"
  let lowering ← IO.ofExcept (Native.Lowering.prepare p "main" scope false)
  let grouped ← IO.ofExcept lowering.render
  let stem := lowering.toModule.helperPrefix
  unless (Vive.C.Service.Body.Parser.translation grouped).any (·.symbol.startsWith stem) &&
      (Vive.C.Service.Body.Parser.catalogOfUnit grouped).cleanup.any (·.name.startsWith scope) do
    throwError "missing qualified worker or destructor"
  -- Reverse search enters the packed word path. Forward search skips
  -- two bytes in the memchr profile before the first matching lane.
  let data : Array UInt8 := #[0,0,90,0,7,90,0,0,0,0,0,0,0]
  let cases_ : List (String × Option UInt64 × UInt64) := [("find",some 0,2),("rfind",none,5)]
  for (unit,code) in [(product.unit,"vv_rt_"),(grouped,stem)] do
    let kernels := (Vive.C.Service.Body.Parser.catalogOfUnit unit).searches
    for (kind,start,want) in cases_ do
      let name := code ++ "scan_byte_" ++ kind ++ "_"
      let some k := kernels.find? (·.entry.startsWith name) | throwError "missing byte search"
      unless k.invoke ⟨data,start,90,none⟩ == some ⟨true,some want⟩ do
        throwError "incorrect byte search index"
      unless k.invoke ⟨data,start,256,none⟩ == some ⟨true,some 13⟩ do
        throwError "out-of-range needle matched a byte"
  -- The fast block declares a local end. With a needle of that name
  -- it searches for 13 instead of 90 and misses the match at byte 2.
  let shadowed := product.unit.definitions.map (·.replace "a2" "end")
  let kernel := (Vive.C.Views.Search.Parser.kernels shadowed).find? (·.entry.startsWith "vv_rt_scan_byte_find_")
  if (kernel.bind (·.invoke ⟨data,some 0,90,none⟩)).isSome then
    throwError "accepted a search whose local bound shadows the needle"

-- In C, < binds more tightly than &. With length 3 the bare guard
-- refuses, while the parenthesized guard admits a read at index zero.
open Vive.C.Service.Body.Parser in
run_cmd
  let vars : Vive.C.Mapped.Body.Vars := [⟨0,"src",.text,false⟩,⟨1,"dst",.word,false⟩]
  let index := "UINT64_C(2) & UINT64_C(1)"
  let reads (lhs : String) :=
    let code := s!"if (!({lhs} < src.len)) goto short_input; dst = src.data[{index}]; goto done;"
    ((tokens code).bind (byteAccess vars)).any fun
      | (.bytes (.load 0 1 _ "done" (some "short_input")),[]) => true
      | _ => false
  unless reads ("(" ++ index ++ ")") && !reads index do
    throwError "byte load guard lost C operator precedence"
