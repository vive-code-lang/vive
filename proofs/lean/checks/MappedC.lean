-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Linked
import Lean
import Vive.C.RuntimeHeader
import Vive.Compiler.Load
import Vive.Compiler.Coverage.Load
import ViveProofs.ABI.Aggregates
import ViveProofs.ABI.Aggregates.Disposal
import ViveProofs.ABI.Aggregates.Signed
import ViveProofs.ABI.Mapped.Host.Profile
import ViveProofs.ABI.Mapped.Owners.Words.Receipts
import ViveProofs.Renderer.Copying.Words
import ViveProofs.Renderer.Copying.Range

namespace ViveChecks.Mapped
open ViveProofs.ABI.Mapped
open Vive.C.Mapped (Heap evaluate)

private def dir := "../../core/tests/integration/checked_optimizer"

private def heap (count : Int) (rows result : UInt64) : Heap where
  address := fun p => if p.root == "result" then result else 4096
  size := fun p => if p.root == "result" then 8 else if p.path.isEmpty then 24 else 16
  integer := fun _ => count
  pointer := fun _ => rows
  stride := fun _ => 24
  argument := fun _ => 0

private def backing : Vive.C.Mapped.Body.Space where
  width := fun _ => 24
  member := fun p path => match p.toNat,path with
    | 4096,["active","size"] => some (.integer 1)
    | 4096,["active","data"] => some (.pointer 8192)
    | 8192,["name"] => some (.array 8194 3 1)
    | 8192,["values"] => some (.object 8200)
    | 8192,["hits"] => some (.integer (-7))
    | 8200,["amount"] => some (.integer 42)
    | 8200,["ready"] => some (.integer (-1))
    | _,_ => none
  byte := fun p => ([97,0,98] : List UInt8)[(p-8194).toNat]?

private def logical (names : Vive.Source.Symbols) (ready : Bool) : List Vive.Core.HostInput :=
  let detail := Vive.Core.HostInput.record names["Detail"]! [.word 42,.boolean ready]
  let row := Vive.Core.HostInput.record names["Row"]! [.text (String.mk ['a',Char.ofNat 0,'b']),detail,.word (UInt64.ofNat (2^64-7))]
  [.record names["Group"]! [.slice [row]],.slice [],.text "",.word 0]

run_cmd
  let files ← Vive.Source.load (dir ++ "/members.vive")
  let binding ← IO.FS.readFile (dir ++ "/members.c-host")
  for style in [true,false] do
    let checked ← IO.ofExcept (Bodies.certifyFiles files binding "inspect" "vive_inspect" style)
    let code := checked.captured.issued
    let host ← IO.ofExcept (Host.inspect code)
    let names := (files.names.getD files.texts.head!.1 {}).nominals
    let supplied := fun flag => (Host.witness? host backing (heap 1 8192 4112) (logical names flag)).isSome
    unless supplied true && !supplied false do throwError "incorrect binding of a nested host value"
    let image := code.result.image
    let header ← Vive.C.RuntimeHeader.read "../../core/runtime"
    for clang in [true,false] do
      let some rt := Vive.C.Views.Runtime.inspect? clang header | throwError "missing range helper"
      let checks : List (Int × UInt64 × UInt64 × Bool) := [
        (0,0,4112,true), (1,0,4112,false), (-1,8192,4112,false), (2^62,8192,4112,false),
        (1,8192,4112,true), (1,8192,4104,style), (1,8192,8200,style)]
      for (n,ptr,dst,ok) in checks do
        let actual := evaluate image.wrapper.footprints (rt.library.link .specified) (heap n ptr dst) image.wrapper.checks.sequence
        unless actual == some ok do throwError "incorrect mapped extent or sibling alias decision"
      -- A preflight failure and an authored refusal have different C replies.
      let run := fun n => image.wrapper.runBody code.product.unit.definitions (rt.library.link .specified)
        (heap n 8192 4112) backing (fun _ => none) 64
      match style,run (-1),run 1 with
      | true,.returned false (some [0]) _,.refused [7] _ => pure ()
      | false,.returned false none _,.returned false none _ => pure ()
      | _,_,_ => throwError "incorrect refusal marker or result"
    let valid := fun text => (Vive.Core.Native.MappedC.inspect code.graph.records code.binding code.proc
      code.product.symbol style text).isOk
    if style then
      if valid (code.result.text.replace "out_result" "out_other") then throwError "accepted a renamed C result"
      for edit in [".ok = true, .out_result = x4", ".refused = true", ".refused = true, .out_result = x3"] do
        if valid (code.result.text.replace ".refused = true, .out_result = x4" edit) then
          throwError "accepted a changed refusal reply"
    for (before,after_) in [
        ("!vv_byte_range_valid(x0, sizeof *x0)","false"),
        ("(uintmax_t)(x0)->active.size","(uintmax_t)(x0)->observed"),
        ("&(x0)->active","&(x0)->observed"),
        ("{ p1, n1 }","{ p1, n2 }")] do
      if valid (code.result.text.replace before after_) then throwError "accepted a changed host binding"

    for (before,after_) in [
        ("->active.size","->observed"),
        ("->values","->name"),
        ("->ready","->amount"),
        ("->hits","->values.amount"),
        ("p_1(&s11, &s12)", "p_1(&s11, &s13)")] do
      let changed := code.product.unit.definitions.map (·.replace before after_)
      if (Vive.Core.Native.MappedC.Bodies.inspect code.graph code.binding changed "inspect"
          code.wrapper.call.target).isOk then throwError "accepted a changed member or worker call"

run_cmd
  let text := "pub fn pair(data:str, go:bool) -> left right:word ! right\n  right = 7\n  guard go\n  left = 42\n  return\n"
  let files : Vive.Source.Files := {texts := [("pair.vive",text)]}
  let c := (← IO.ofExcept (Host.certifyGenerated files "pair" "vive_pair" true)).captured.issued
  let header ← Vive.C.RuntimeHeader.read "../../core/runtime"
  let some rt := Vive.C.Views.Runtime.inspect? true header | throwError "missing range helper"
  let run := fun go => c.wrapper.runBody c.product.unit.definitions (rt.library.link .specified)
    {heap 0 0 0 with argument := fun name => if name == "x1" then go else 0} backing (fun _ => none) 32
  match run 0,run 1 with
  | .refused [0,7] _,.returned true (some [42,7]) _ => pure ()
  | _,_ => throwError "incorrect partial refusal"

run_cmd
  for (path,name) in [("scalar-inputs/host-reads/positive.vive","read_repeated"),("defradb-ordering/host.vive","ordering_host")] do
    let supplied ← Vive.Source.load ("../../core/bench/" ++ path)
    let _ ← IO.ofExcept (Host.certifyGenerated supplied name "vive_entry")
  let files ← Vive.Source.load (dir ++ "/hosts.vive")
  for style in [true,false] do
    let _ ← IO.ofExcept (Host.certifyGenerated files "guarded" "vive_entry" style)
  let entry := (← IO.ofExcept (Host.certifyGenerated files "dynamic" "vive_entry")).captured
  let p := entry.issued.product
  let header := p.publicHeader.replace "uint64_t field_value;" "bool field_value;"
  if (Vive.Compiler.Rendered.Host.readArtifact entry.input "dynamic" {symbol := "vive_entry"}
      (.ok {p with typedHeader := some header})).isOk then throwError "accepted a different public record layout"
  let bad := p.unit.definitions.map (·.replace "if (!(a1 < s4.len)) goto L5; " "")
  if (Vive.Core.Native.MappedC.Bodies.inspect entry.issued.graph entry.issued.binding bad "dynamic"
      entry.issued.wrapper.call.target).isOk then throwError "accepted an unguarded dynamic index"

run_cmd
  let path := "../../surface/tests/host-fields/captures/direct-core.vive"
  let files ← Vive.Source.load path
  let _ ← IO.ofExcept (Host.verifyFiles files "core_iterated")

run_cmd
  let header ← Vive.C.RuntimeHeader.read "../../core/runtime"
  if (Vive.C.Mapped.Owners.Runtime.inspect? true (header.replace "vv_payload_alloc(bytes)" "vv_payload_alloc(count)")).isSome then
    throwError "accepted an undersized owner allocation"
  unless Vive.C.Copying.RangeChecked header do throwError "missing disjoint copy helpers"
  if Vive.C.Copying.RangeChecked (header.replace "(stop - first) * width" "stop * width") then
    throwError "accepted a copy extending beyond the end of the range"
  if Vive.C.Copying.Checked (header.replace "8 * element);" "7 * element);") then
    throwError "accepted disjoint copies with a gap at count 16"
  for mode in [true,false] do
    unless (Host.runtime? ⟨mode,mode,mode⟩ ⟨mode,mode⟩ header).isSome do throwError "missing mapped runtime"
  for (path,name,token,changed) in [
      ("numeric/division/host-core.vive","core_run","d != 0","n != 0"),
      ("numeric/division/host-core.vive","core_selected","n % d","n / d"),
      ("numeric/shifts/host-core.vive","core_run","& 63","& 31"),
      ("host-ordering/algorithm/core-accessor-control.vive","core_ordering","s7, s8)","s8, s7)")] do
    let files ← Vive.Source.load ("../../surface/tests/" ++ path)
    let entry := (← IO.ofExcept (Host.verifyFiles files name)).captured.issued
    let bad := entry.product.unit.definitions.map (·.replace token changed)
    if (Vive.Core.Native.MappedC.Bodies.inspect entry.graph entry.binding bad name
        entry.wrapper.call.target).isOk then throwError "accepted a changed arithmetic operand"

run_cmd
  let src ← Vive.Compiler.Coverage.loadFile "../../surface/tests/build/library/outcome.vive"
  let (graph,_) ← IO.ofExcept (src.program.prepareRoots "run")
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph "run" "" false)
  let request : Vive.Compiler.Rendered.Request := {symbol := "vive_entry"}
  let issued ← IO.ofExcept (request.emit src.program "run")
  let read_ := fun u => Vive.Compiler.Rendered.Aggregates.Public.read graph l.graph "run" 1 2 false (.ok u)
  let call ← IO.ofExcept (read_ issued)
  let service : Vive.C.Scalar.Foreign.Service Unit := fun _ _ u => (⟨false,#[]⟩,u)
  let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 (some 88) true)
  for (n,address,expected) in [(0,72,some (0,0)),(9,72,some (1,9)),(10,72,none),(9,64,none)] do
    let dst := fun i => if i == 0 then 64 else address
    let (.returned ok none out,_) := ViveProofs.ABI.Aggregates.Public.run call service [n] dst caller () 50
      | throwError "incomplete tuple call"
    let (a,b) := expected.getD (88,88)
    unless ok == expected.isSome && (out 64).bind (·.contents) == some a && (out 72).bind (·.contents) == some b do
      throwError "wrong result after validating the input and both destinations"
  let edited := issued.unit.definitions.map (·.replace "UINT64_C(9)" "UINT64_C(10)")
  if (read_ {issued with unit := {issued.unit with definitions := edited}}).isOk then
    throwError "accepted a changed domain at the tuple boundary"

open Vive.Compiler Vive.C.Mapped.Body in
run_cmd
  let source ← IO.ofExcept (Vive.Compiler.fromSource "record Box value:word derive copy forget
fn read(b:Box, i:u32):word => b.value +% word(i)
fn masked(x:word):word => (x >> 1) & 255
pub fn test(val x:word):word => read(Box(masked(x)),255)")
  let (graph,_) ← IO.ofExcept (source.prepareRoots "test")
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph "test" "" false)
  let request : Rendered.Request := {symbol := "vive_entry"}
  let issued ← IO.ofExcept (request.emit source "test")
  let read := fun c => Rendered.Aggregates.Staged.read graph l.graph "test" c
  let _ ← IO.ofExcept (read issued)
  let service : Vive.C.Scalar.Foreign.Service _root_.Unit := fun _ _ u => (⟨false,#[]⟩,u)
  let old : Public.Cell := ⟨.word 0,none⟩
  let result := (Public.invoke issued service [.word 0x400000004] (some old) () 100).1
  unless result == .returned true (some ⟨.word 257,none⟩) do throwError "incorrect u32 conversion"
  let definitions := issued.unit.definitions.map (·.replace "uint32_t s" "uint16_t s")
  if (read {issued with unit := {issued.unit with definitions}}).isOk then
    throwError "accepted a changed local width"

run_cmd
  let source ← Vive.Compiler.load "../../core/tests/integration/private_resource_headers/provider.vive"
  let name := "hidden_roundtrip"
  let (graph,_) ← IO.ofExcept (source.prepareRoots name)
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph name "" false)
  let code ← IO.ofExcept (ViveProofs.ABI.Aggregates.inspect graph l name)
  let request : Vive.Compiler.Rendered.Request := {symbol := "vive_hidden"}
  let call ← IO.ofExcept (Vive.Compiler.Rendered.Aggregates.Public.read graph l.graph name 1 1 false (request.emit source name))
  let service : Vive.C.Scalar.Foreign.Service Nat := fun _ _ i => (⟨false,#[]⟩,i+1)
  let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 none true)
  let (.returned true none out,0) := ViveProofs.ABI.Aggregates.Public.run call service [57] (fun _ => 64) caller 0 10
    | throwError "private aggregate failed to produce a public result"
  unless (out 64).bind (·.contents) == some 57 do throwError "incorrect aggregate field published"
  for unit_ in [
      {code.unit with declarations := code.unit.declarations.map (·.replace "uint64_t f0" "uint32_t f0")},
      {code.unit with definitions := code.unit.definitions.map (·.replace ".f0" ".f1")}] do
    let inventory := Vive.Core.Native.MappedC.Bodies.unitInventory graph unit_
    if (Vive.Core.Native.MappedC.Bodies.group inventory (name,l.toModule.symbol name)).isOk then
      throwError "accepted a changed automatic struct member"

open Vive.C.Mapped.Body (Datum Space) in
run_cmd
  let byte := Vive.C.Mapped.Body.Public.Input.fixed Vive.Core.IntDomain.octet.rep
  let signed := fun (v : Int) => Vive.C.Mapped.Body.Public.Input.fixed ⟨true,.u64⟩ (Vive.Core.intWord v)
  let cases_ : List (String × String × List (List Vive.C.Mapped.Body.Public.Input × Option Datum)) := [
    ("structured/holdouts","late_trap",[([.word 2],some (.tagged 1 0 [.word 1,.word 3])),([.word 63],none)]),
    ("records/patterns/named-match","run",[([.word 3,.flag true],some (.word 81)),([.word 3,.flag false],some (.word 140))]),
    ("results/returned","bool_input",[([.flag true],some (.tagged 0 0 [.flag false]))]),
    ("../spec/examples/outcome-match-value","produce",[([.word 0,.word 0],some (.tagged 1 0 [.product [.word 2,.word 9]]))]),
    ("../spec/examples/value-record","between",[
      ([byte 255,byte 128,byte 255],some (.flag true)),([byte 0,byte 128,byte 255],some (.flag false))]),
    ("numeric/signed/outcomes/source","record_boundary",[
      ([signed (-9),.flag true],some (.tagged 0 0 [.product [.word (Vive.Core.intWord (-9)),.flag true]]))]),
    ("inference/contexts/scalar","compare",[([.word 3],some (.flag true))]),
    ("structured/outcomes","scalar",[([.flag true],some (.word 1)),([.flag false],some (.word 0))]),
    ("propagation/program","typed",[([],some (.tagged 1 1 [.word 0]))]),
    ("results/matched","route",[([.word 0],some (.tagged 1 1 [.word 20])),([.word 2],some (.tagged 0 0 [.word 2]))]),
    ("modules/forwarders/bindings","accept",[([.word 2],some (.tagged 0 0 [.word 2]))]),
    ("modules/forwarders/bindings","refuse",[([.word 2],some (.tagged 1 1 [.word 0]))])]
  for (path,name,samples) in cases_ do
    let source ← Vive.Compiler.Coverage.loadFile ("../../surface/tests/" ++ path ++ ".vive")
    let (graph,_) ← IO.ofExcept (source.program.prepareRoots name)
    let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph name "" false)
    let unit_ := (← IO.ofExcept (Vive.Compiler.Rendered.Aggregates.verify graph l name)).1.unit
    let symbol := l.toModule.symbol name
    let space : Space := ⟨fun _ => 0,fun _ _ => none,fun _ => none⟩
    let service : Vive.C.Scalar.Foreign.Service Unit := fun _ _ u => (⟨false,#[]⟩,u)
    let request : Vive.Compiler.Rendered.Request := {symbol := "vive_entry"}
    let public_ ← IO.ofExcept (request.emit source.program name)
    let ⟨_,c⟩ ← IO.ofExcept (Vive.Compiler.Rendered.Aggregates.Staged.read graph l.graph name public_)
    let old := some (c.adapter.stage.cell (if (c.adapter.stage matches .snapshot _) then .tagged 0 0 [.word 999] else .word 999))
    let run := fun args => (Vive.C.Mapped.Body.Public.invoke public_ service args old () 100).1
    for (args,expected) in samples do
      let (.returned ok slots,_) := Vive.C.Mapped.Body.Providers.invoke unit_ space service symbol
        (Vive.C.Mapped.Body.Public.supplied args) () 100 | throwError "incomplete tagged worker"
      unless ok == expected.isSome && slots args.length == expected do throwError "incorrect arm or overflow outcome"
      let cell : Option Vive.C.Mapped.Body.Public.Cell := match expected with
        | none => old
        | some (.flag b) => some ⟨.word (if b then 1 else 0),none⟩
        | some (.word n) => some ⟨.word n,none⟩
        | some value => some ⟨value,some 1⟩
      unless run args == .returned ok cell do throwError "incorrect public result for {name}"
    if name == "record_boundary" then
      unless run [signed (-10),.flag true] == .returned false old do throwError "invalid signed input overwrote the snapshot"
    if name == "route" then
      unless run [.word 11] == .returned false old do throwError "invalid input overwrote the snapshot"
      for (part,replace_) in [(".ready = 1;",".ready = 0;"),("UINT64_C(10)","UINT64_C(11)"),
          ("uint8_t tag;","uint32_t tag;")] do
        let edit := fun (s : String) => s.replace part replace_
        let u := {public_.unit with declarations := public_.unit.declarations.map edit, definitions := public_.unit.definitions.map edit}
        if (Vive.Compiler.Rendered.Aggregates.Staged.read graph l.graph name {public_ with unit := u}).isOk then
          throwError "accepted changed {part}"
    let edits := match name with
      | "between" => [("(uint8_t)","(int8_t)")]
      | "record_boundary" => [("int64_t f0;","uint64_t f0;")]
      | "late_trap" => [(".tag = 1",".tag = 0"),(".f1 =", ".f0 ="),("__builtin_add_overflow","__builtin_sub_overflow")]
      | "typed" => [("L2: goto L3;", "L2: goto L5;")]
      | "run" => [("s3.f1;","s3.f3;"),("type_4 f1;","type_5 f1;"),("drop_4(type_4 *p) {","drop_4(type_4 *p) { p->f0 = 1;")]
      | "route" => [("if (!(s2.tag == 0)) goto L2; ",""),(".f1;",".f0;")]
      | _ => [("return true;","return false;")]
    for (from_,to_) in edits do
      let edit := fun (s : String) => s.replace from_ to_
      let bad := {unit_ with declarations := unit_.declarations.map edit, definitions := unit_.definitions.map edit}
      if (Vive.Compiler.Rendered.Aggregates.inspect graph l.graph name symbol bad).isOk then
        throwError "accepted changed {from_}"


open Vive.C.Mapped.Body (Datum) in
run_cmd
  let service : Vive.C.Scalar.Foreign.Service Unit := fun _ _ u => (⟨false,#[]⟩,u)
  let old := some (Vive.C.Mapped.Body.Public.Cell.mk (.word 99) (some 0))
  let bits := Vive.Core.intWord
  for (path,name) in [("outcomes","produce"),("records","helper")] do
    let source ← Vive.Compiler.Coverage.loadFile ("../../surface/tests/numeric/signed/" ++ path ++ "/source.vive")
    let (g,_) ← IO.ofExcept (source.program.prepareRoots name)
    let req : Vive.Compiler.Rendered.Request := {symbol := "vive_entry"}
    let u ← IO.ofExcept (req.emit source.program name)
    let changed := fun (s : String) => (s.replace "if (vv_rt_p_0(" "if (!vv_rt_p_0(").replace ") != 1) return false;" ")) return false;"
    let bad := {u with unit := {u.unit with definitions := u.unit.definitions.map changed}}
    if name == "produce" then
      let read := Vive.Compiler.Rendered.Aggregates.Staged.read g g name
      unless (read u).isOk && !(read bad).isOk do throwError "unchecked signed result status"
      let call := fun x => (Vive.C.Mapped.Body.Public.invoke u service [.fixed ⟨true,.u64⟩ (bits x),.flag false] old () 80).1
      unless call (-3) == .returned true (some ⟨.tagged 1 1 [.word (bits (-3))],some 1⟩) &&
          call 4 == .returned false old do throwError "confused an error value with a fault"
    else
      let read := Vive.Compiler.Rendered.Aggregates.Incoming.read g g name
      unless (read u).isOk && !(read bad).isOk do throwError "unchecked signed snapshot status"
      let call := fun (x : Int) =>
        let f : Vive.C.Mapped.Body.Snapshots.Caller := {
          address := fun v => if v == "result" then 128 else 64
          size := fun _ => 32
          align := fun _ => 8
          ready := fun _ => some 1
          data := fun v => if v == "x0" then some (.product [.word (bits x),.word 5,.flag true]) else some (.word (bits (-1)))}
        (Vive.C.Mapped.Body.Snapshots.invoke u service f old () 80).1
      unless call (-8) == .returned true (some ⟨.product [.word (bits (-9)),.word 5,.flag false],some 1⟩) &&
          call (-9) == .returned false old do throwError "incorrect result after a nested checked operation"

  let name := "doc_stream_action"
  let source ← Vive.Compiler.Coverage.loadFile ("../../surface/tests/named-exports/" ++ name ++ ".vive")
  let (graph,_) ← IO.ofExcept (source.program.prepareRoots name)
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph name "" false)
  let unit_ := (← IO.ofExcept (Vive.Compiler.Rendered.Aggregates.verify graph l name)).1.unit
  let symbol := l.toModule.symbol name
  let bad := {unit_ with definitions := unit_.definitions.map (·.replace "(*a0).tag;" "(*a2).tag;")}
  if (Vive.Compiler.Rendered.Aggregates.inspect graph l.graph name symbol bad).isOk then
    throwError "accepted a read of the uninitialized output tag"

open Vive.C.Mapped.Body (Datum) in
run_cmd
  let source ← Vive.Compiler.Coverage.loadFile "../../surface/tests/public-outcomes/entry.vive"
  let name := "pick"
  let (graph,_) ← IO.ofExcept (source.program.prepareRoots name)
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph name "" false)
  let request : Vive.Compiler.Rendered.Request := {symbol := "vive_entry"}
  let u ← IO.ofExcept (request.emit source.program name)
  let certify := Vive.Compiler.Rendered.Aggregates.Incoming.read graph l.graph name
  unless (certify u).isOk do throwError "unverified public snapshot inputs"
  let lhs := Datum.tagged 0 0 [.word 6]
  let rhs := Datum.tagged 1 1 [.word 2]
  let service : Vive.C.Scalar.Foreign.Service Unit := fun _ _ st => (⟨false,#[]⟩,st)
  let old := some (Vive.C.Mapped.Body.Public.Cell.mk rhs (some 1))
  let run := fun (pos : UInt64) (byte : UInt8) (left : Option Datum) (flag : Bool) =>
    let f : Vive.C.Mapped.Body.Snapshots.Caller := {
      address := fun x => if x == "x0" then pos else if x == "x1" then 128 else 192
      size := fun _ => 24
      align := fun _ => 8
      ready := fun x => some (if x == "x0" then byte else 1)
      data := fun x => if x == "x0" then left else if x == "x1" then some rhs else some (.flag flag)}
    (Vive.C.Mapped.Body.Snapshots.invoke u service f old () 20).1
  for flag in [false,true] do
    let result := some (Vive.C.Mapped.Body.Public.Cell.mk (if flag then lhs else rhs) (some 1))
    unless run 64 1 (some lhs) flag == .returned true result do throwError "wrong selected snapshot"
  for (pos,byte,value) in [(176,1,some lhs),(65,1,some lhs),(64,0,none),(64,1,some (.tagged 0 0 [.word 8])),
      (64,1,some (.tagged 2 0 []))] do
    unless run pos byte value true == .returned false old do throwError "invalid snapshot committed"
  for (key,change_) in [("x0->ready","x1->ready"),("tag == 1","tag == 0"),("overlap(x0,","overlap(x1,")] do
    let bad := {u.unit with definitions := u.unit.definitions.map (·.replace key change_)}
    if (certify {u with unit := bad}).isOk then throwError "accepted changed {key}"

run_cmd
  let input ← Vive.Compiler.Coverage.loadFile "../../surface/tests/records/native/products.vive"
  let (graph,_) ← IO.ofExcept (input.program.prepareRoots "reduce")
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph "reduce" "" false)
  let unit_ := (← IO.ofExcept (Vive.Compiler.Rendered.Aggregates.verify graph l "reduce")).1.unit
  for field in [".f1.f0",".f0.f1",".f0.f2"] do
    let bad := {unit_ with definitions := unit_.definitions.map (·.replace ".f0.f0" field)}
    if (Vive.Compiler.Rendered.Aggregates.inspect graph l.graph "reduce" (l.toModule.symbol "reduce") bad).isOk then
      throwError "accepted a different nested record projection"

open Vive.C.Mapped.Body (Datum Space) in
run_cmd
  let file := "../../surface/tests/modules/composition/provider.vive"
  let (graph,_) ← IO.ofExcept ((← Vive.Compiler.load file).prepareRoots "create_box")
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph "create_box" "" false)
  let _ ← IO.ofExcept (Vive.Compiler.Rendered.Aggregates.verify graph l "create_box")
  let file := "../../surface/tests/pattern-in-scope/provider.vive"
  let (graph,_) ← IO.ofExcept ((← Vive.Compiler.load file).prepareRoots "open_reader")
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph "open_reader" "" false)
  let unit_ := (← IO.ofExcept (Vive.Compiler.Rendered.Aggregates.verify graph l "open_reader")).1.unit
  let space : Space := ⟨fun _ => 0,fun _ _ => none,fun _ => none⟩
  let symbol := l.toModule.symbol "open_reader"
  for flag in [true,false] do
    let service : Vive.C.Scalar.Foreign.Service Nat := fun _ _ n =>
      (⟨flag,#[if flag then some 67 else none,some 23]⟩,n+1)
    let (.returned ok dst,1) := Vive.C.Mapped.Body.Providers.invoke unit_ space service symbol
      (fun _ => none) 0 20 | throwError "incomplete reader construction"
    let valid := if ok then dst 0 == some (.product [.word 67]) else dst 1 == some (.word 23)
    unless ok == flag && valid do throwError "lost the returned resource or error"
  let bad := {unit_ with definitions := unit_.definitions.map (·.replace "L3:  goto L4;" "L3: goto L5;")}
  if (Vive.Compiler.Rendered.Aggregates.inspect graph l.graph "open_reader" symbol bad).isOk then
    throwError "accepted a constructor with the wrong move successor"

run_cmd
  let source := "pub record Pair n:u64 chosen:bool derive copy forget
fn make(n:u64):Pair => Pair(n,true)
pub fn choice(n:u64 flag:bool):Pair
  let picked:Pair
  if flag
    picked = make(n)
  else
    picked = Pair(0,false)
  return picked
"
  let input ← IO.ofExcept (Vive.Compiler.Coverage.FileInput.admit {texts := [("choice.vive",source)]})
  let (graph,_) ← IO.ofExcept (input.program.prepareRoots "choice")
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph "choice" "" false)
  let unit_ := (← IO.ofExcept (Vive.Compiler.Rendered.Aggregates.verify graph l "choice")).1.unit
  let bad := {unit_ with definitions := unit_.definitions.map (·.replace "&s3)" "&(*a2))")}
  if (Vive.Compiler.Rendered.Aggregates.inspect graph l.graph "choice" (l.toModule.symbol "choice") bad).isOk then
    throwError "accepted a returned record in the wrong destination"

open Vive.C.Mapped.Body (Datum Space) in
run_cmd
  let p ← IO.ofExcept (Vive.Compiler.fromSource
    "pub opaque record Ticket dispose c release_ticket serial:word tag:word
pub proc discard in ticket:Ticket ok - err -
  drop ticket
  return ok
end")
  let (g,_) ← IO.ofExcept (p.prepareRoots "discard")
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare g "discard" "" false)
  let u := (← IO.ofExcept (Vive.Compiler.Rendered.Emitted.read l)).unit
  let sym := l.toModule.symbol "discard"
  let check := Vive.Core.Native.MappedC.Bodies.inspectDisposal g "discard" sym
  let some _ := check u | throwError "missing disposer"
  let space : Space := ⟨fun _ => 0,fun _ _ => none,fun _ => none⟩
  let service : Vive.C.Scalar.Foreign.Service Nat := fun name args n =>
    (⟨false,#[]⟩,if name == "release_ticket" && args == #[some 3,some 17] then n+1 else n+2)
  let initial := [Datum.product [.word 3,.word 17]]
  let (.returned true _,1) := Vive.C.Mapped.Body.Providers.invoke u space service sym (initial[·]?) 0 2
    | throwError "wrong disposer invocation"
  let bad := u.declarations.map (·.replace "a->f0, a->f1" "a->f1, a->f0")
  if (check {u with declarations := bad}).isSome then throwError "accepted reordered disposer arguments"

run_cmd
  let source := "pub record Leaf n:u64 ready:bool derive copy forget
record Bundle item:Leaf tail:u64 derive copy forget
record Shell data:Bundle derive copy forget
record Crate shell:Shell derive copy forget
fn save(x:Bundle):Bundle => x
fn lift(x:Crate):Crate => x
pub fn pick(n:u64 flag:bool):u64
  source := Bundle(Leaf(n,flag),7)
  copy := lift(Crate(Shell(save(source))))
  if copy.shell.data.item.ready
    return copy.shell.data.item.n
  return copy.shell.data.tail
"
  let input ← IO.ofExcept (Vive.Compiler.Coverage.FileInput.admit {texts := [("pick.vive",source)]})
  let (graph,_) ← IO.ofExcept (input.program.prepareRoots "pick")
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph "pick" "" false)
  let unit_ := (← IO.ofExcept (Vive.Compiler.Rendered.Aggregates.verify graph l "pick")).1.unit
  for (fragment,replacement) in [("s9.f0.f1","s9.f0.f0"),("s10.f0.f0.f1 = s9.f1;",""),
      ("s10.f0.f0 = s9;","s10.f0 = s9;")] do
    let bad := {unit_ with definitions := unit_.definitions.map (·.replace fragment replacement)}
    if (Vive.Compiler.Rendered.Aggregates.inspect graph l.graph "pick" (l.toModule.symbol "pick") bad).isOk then
      throwError "incorrect nested constructor in a target profile"

open Vive.C.Mapped.Body (Datum Space) in
run_cmd
  let path := "../../core/design/protocol-obligations/commit-ticket/attempt.vive"
  let (graph,_) ← IO.ofExcept ((← Vive.Compiler.load path).prepareRoots "begin")
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph "begin" "" false)
  let unit_ := (← IO.ofExcept (Vive.Compiler.Rendered.Aggregates.verify graph l "begin")).1.unit
  let mem : Space := ⟨fun _ => 0,fun _ _ => none,fun _ => none⟩
  let initial := [Datum.word 5,.word 11]
  let symbol := l.toModule.symbol "begin"
  for flag in [true,false] do
    let service : Vive.C.Scalar.Foreign.Service Bool := fun name args _ =>
      (⟨flag,#[]⟩,name == "ct_begin" && args == #[some 5,some 11])
    let (.returned ok dst,true) := Vive.C.Mapped.Body.Providers.invoke unit_ mem service symbol
      (initial[·]?) false 20 | throwError "different provider input"
    unless ok == flag && (!ok || dst 2 == some (.product [.word 5,.word 11])) do throwError "incorrect transaction result"
  let bad := {unit_ with definitions := unit_.definitions.map (·.replace "ct_begin(" "ct_write(")}
  if (Vive.Compiler.Rendered.Aggregates.inspect graph l.graph "begin" symbol bad).isOk then
    throwError "accepted the wrong transaction provider"

open Vive.C.Mapped.Body in
run_cmd
  let input ← IO.ofExcept (Vive.Compiler.fromSource "pub host Row key:word
pub fn lookup(rows:Row[], first stop key:word) -> found:word
  for i in first..stop
    if rows[i].key == key return i
  return stop")
  let req : Vive.Compiler.Rendered.Request := {symbol := "vive_entry"}
  let cert ← IO.ofExcept (Vive.Compiler.Rendered.Host.Profile.read input "lookup" req (req.emit input "lookup"))
  let hot := cert.hot.artifact
  let defs := parseUnit hot.product.unit.definitions
  let cells := [Datum.sequence ⟨4096,5⟩,.word 4,.word 2,.word 0]
  let .returned true result := Vive.C.Mapped.Body.run backing defs 16
    (start defs hot.result.image.wrapper.call.target (cells[·]?)) | throwError "empty lookup failed"
  unless result 4 == some (.word 2) do throwError "lookup started past the stop"
  let bad := hot.product.unit.definitions.map (·.replace "a2 <= (*a0).len" "a1 <= (*a0).len")
  let inv := Vive.Core.Native.MappedC.Bodies.inventory hot.graph hot.binding bad
  if (Vive.Core.Native.MappedC.Bodies.attach inv "lookup" hot.result.image.wrapper).isOk then
    throwError "accepted a capacity check against the starting cursor"

open Vive.C.Mapped.Body in
run_cmd
  let source := "pub host Point value:word
pub proc scan in val a:slice<Point> val b:slice<Point> val first:word val stop:word out?:word ok = out err =
  locals i:word p:Point q:Point x:word y:word
  set i first
loop:
  get p a i else short
  get q b i else short
  field x p Point.value
  field y q Point.value
  clear p
  clear q
  eq x y -> next done
next:
  add i i 1
  lt i stop -> loop done
done:
  set out i
  return ok
short:
  return err
end"
  let seek := (source.replace "add i i 1" "sub i i 2").replace "lt i stop -> loop done" "eq stop i -> done loop"
  let seek := seek.replace "loop:\n" "loop:\n  eq first 127 -> done read\nread:\n"
  let bounded := seek.replace "eq first 127" "eq i 1"
  let cap := source.replace "loop:\n" "loop:\n  lt i 5 -> read done\nread:\n"
  let req : Vive.Compiler.Rendered.Request := {symbol := "vive_entry"}
  let header ← Vive.C.RuntimeHeader.read "../../core/runtime"
  let some loops := Host.readLoops header | throwError "missing count and span helpers"
  let unsafeSpan := header.replace "count <= (extent - first) / step" "count <= extent / step"
  if (Host.runtime? ⟨true,true,true⟩ ⟨true,true⟩ unsafeSpan).isSome then
    throwError "accepted a span that ignored the initial index"
  let space : Space := ⟨fun _ => 8,fun p _ => some (.integer p.toNat),fun _ => none⟩
  for (text,runs,edits) in [
      (source,[(5,5,1,5,some 5),(5,3,1,5,none),(1,5,1,0,none),(5,5,1,0,some 2)],
        [("s11.len /","s10.len /"),("laps >= UINT64_C(4)","laps >= UINT64_C(0)"),
         ("if (!(s5 < s10.len)) goto L16; ",""),("if (s5 < a3) goto L5_ordered_0_5","if (s5 < a3) goto L5_ordered_0_6")]),
      (bounded,[(10,10,9,0,some 1),(0,0,1,0,some 1)],
        [("VV_LOOP_NE, false","VV_LOOP_NE, true")]),
      (cap,[(5,5,1,6,some 5),(4,4,5,6,some 5),(4,4,1,6,none)],
        [("UINT64_C(5) <= s11.len","UINT64_C(4) <= s11.len")]),
      (seek,[(10,10,9,1,some 1),(10,9,9,1,none),(10,10,3,0,none),(128,128,127,119,some 127)],
        [("VV_LOOP_NE, true","VV_LOOP_LT, true"),("laps, s11.len","laps, s10.len"),
         ("true, UINT64_C(2))","false, UINT64_C(2))")])] do
    let input ← IO.ofExcept (Vive.Compiler.fromSource text)
    let raw ← IO.ofExcept (req.emit input "scan")
    let cert ← IO.ofExcept (Vive.Compiler.Rendered.Host.Profile.read input "scan" req (.ok raw))
    let hot := cert.hot.artifact
    let defs := parseUnit hot.product.unit.definitions
    for (n,m,first,stop,expected) in runs do
      let cells := [Datum.sequence ⟨4096,n⟩,.sequence ⟨4096,m⟩,.word first,.word stop]
      let .returned ok result := Vive.C.Mapped.Body.run space defs 60
        (start defs hot.result.image.wrapper.call.target (cells[·]?)) (loops := loops)
        | throwError "incomplete host loop"
      unless ok == expected.isSome && expected.all (fun v => result 4 == some (.word v)) do
        throwError "wrong first lap or refusal"
    for (before,after_) in edits do
      let changed := raw.unit.definitions.map (·.replace before after_)
      let bad := {raw with unit := {raw.unit with definitions := changed}}
      if (Vive.Compiler.Rendered.Host.Profile.side input "scan" req (.ok bad) true).isOk then
        throwError "accepted changed host loop at {before}"

open Vive.C.Mapped.Body in
run_cmd
  let name := "sum_pairs"
  let files ← Vive.Source.load (dir ++ "/hosts.vive")
  let cert ← IO.ofExcept (Host.Profile.verifyFiles files name)
  let space : Space := {
    width := fun _ => 8
    member := fun ptr path =>
      if path == ["field_value"] && 4096 ≤ ptr && ptr < 4136 then some (.integer (ptr.toNat - 4096)) else none
    byte := fun _ => none }
  for fast in [false,true] do
    let side := (cert.profiles.choose fast).artifact
    let defs := parseUnit side.product.unit.definitions
    for count in [2,3] do
      let cells := [Datum.sequence ⟨4096,5⟩,.word count]
      let .returned true result := Vive.C.Mapped.Body.run space defs 60
        (start defs side.result.image.wrapper.call.target (cells[·]?)) | throwError "pair worker failed"
      unless result 2 == some (.word 48) do throwError "sum includes an incomplete pair"
  let hot := cert.profiles.hot.artifact
  let bad := hot.product.unit.definitions.map (·.replace ".len / UINT64_C(2)" ".len / UINT64_C(1)")
  let inv := Vive.Core.Native.MappedC.Bodies.inventory hot.graph hot.binding bad
  if (Vive.Core.Native.MappedC.Bodies.attach inv name hot.result.image.wrapper).isOk then
    throwError "accepted a count admitting out-of-bounds pairs"

open Vive.C.Mapped.Owners (Event) in
run_cmd
  let files ← Vive.Source.load (dir ++ "/hosts.vive")
  let proof ← IO.ofExcept (Owners.verifyFiles files "stored")
  unless (Vive.Compiler.Rendered.Host.Owners.accounts? proof.image.host.program "stored").isSome do
    throwError "missing owner identity accounting"
  let e := proof.captured.issued
  let hdr ← Vive.C.RuntimeHeader.read "../../core/runtime"
  if (Vive.C.Resources.Transfer.checked (hdr.replace "memmove(bytes + (size_t)dest" "memcpy(bytes + (size_t)dest")) then
    throwError "accepted a disjoint-only intrinsic for overlapping vector intervals"
  let point := heap 0 4096 8192
  let space := {backing with member := fun p path =>
    if p == 4096 && path == ["field_value"] then some (.integer 42) else none}
  for grant in [false,true] do
    let some rt := Owners.runtime? {} ⟨true,true⟩ grant hdr | throwError "missing owner helpers"
    let (.returned ok cells,l) := Vive.C.Mapped.Owners.invoke rt.owners.library.link (fun _ _ _ => grant)
      .specified space e.product.unit.definitions e.wrapper.call.target (e.wrapper.cells point) 10
      | throwError "owner worker failed"
    let expected := if grant then #[Event.allocate .overwrite 1 (some 0),.free (some 0)] else #[Event.allocate .overwrite 1 none]
    unless ok == grant && (!ok || cells 1 == some (.word 42)) && l.events == expected && l.held == 0 do
      throwError "unexpected owner result or release"
  let bad := e.product.unit.definitions.map (·.replace ".data[UINT64_C(0)]" ".data[UINT64_C(1)]")
  let inv := Vive.Core.Native.MappedC.Bodies.inventory e.graph e.binding bad
  if (Vive.Core.Native.MappedC.Owners.attach inv "stored" e.wrapper).isOk then
    throwError "accepted a forwarded load from an uninitialized cell"

open Vive.Core in
run_cmd
  let files ← Vive.Source.load "../../core/tests/integration/initialization/owners.vive"
  for name in ["filled","partial","gap","mostly_zero","large"] do
    let file ← IO.ofExcept (Owners.Words.verifyFiles files name)
    let im := file.image
    unless (Reference.FrameOccupancy.Composition.certify im.selected.target.declarations im.selected.target name).isOk do
      throwError "owner identity check failed"
    if name == "large" then
      let (.returned false _,l) := Vive.C.Mapped.Owners.run .specified (fun _ _ _ => true) .specified
        Vive.C.Mapped.Owners.vacant (Owners.Words.unit im).unit 10 (Owners.Words.start im [])
        | throwError "expected size refusal"
      unless l.attempts == 1 && l.events.isEmpty && l.created == 0 do
        throwError "oversized owner reached allocator"
    if name == "gap" then
      let original := im.product.unit
      let shorter := original.definitions.map (·.replace "UINT64_C(2) * sizeof(uint64_t)" "UINT64_C(1) * sizeof(uint64_t)")
      let inv := Native.MappedC.Bodies.unitInventory im.selected.target {original with definitions := shorter}
      if (Native.MappedC.Owners.certify inv (name,im.public_.adapter.target)).isOk then
        throwError "accepted a dynamic load with one indeterminate cell"

run_cmd
  for (file,name) in [
      ("bench/resource/fault-stack/frame-occupancy.vive","call_transfer"),
      ("bench/resource/fault-stack/frame-occupancy.vive","observe_transfer"),
      ("tests/integration/checked_optimizer/accesses.vive","repainted"),
      ("design/read-span.vive","query"),
      ("spec/examples/storage-scalar-extend.vive","main"),
      ("spec/examples/storage-scalar-copy.vive","main"),
      ("bench/buffer-shrink/budget.vive","budget"),
      ("bench/resource/fault-stack/returns.vive","main")] do
    let files ← Vive.Source.load ("../../core/" ++ file)
    let proof ← IO.ofExcept (Owners.Words.verifyFiles files name)
    if name == "repainted" then
      let im := proof.image
      let original := im.product.unit
      let altered := original.definitions.map (·.replace "UINT64_C(88)" "UINT64_C(89)")
      let inv := Vive.Core.Native.MappedC.Bodies.unitInventory im.selected.target {original with definitions := altered}
      if (Vive.Compiler.Rendered.Owners.inspect inv (name,im.public_.adapter.target)).isOk then
        throwError "accepted changed owner data written through a callee"

  let files ← Vive.Source.load "../../core/bench/scalar-inputs/borrowed.vive"
  let vec ← IO.ofExcept (Owners.Words.verifyFiles files "capacity_write")
  let original := vec.image.product.unit
  let wrong := original.declarations.map (·.replace "vv_buffer_free(p)" "vv_slots_free(p)")
  let inv := Vive.Core.Native.MappedC.Bodies.unitInventory vec.image.selected.target {original with declarations := wrong}
  if (Vive.Compiler.Rendered.Owners.inspect inv ("capacity_write",vec.image.public_.adapter.target)).isOk then
    throwError "accepted an incorrect vector destructor in the linked unit"

  let files ← Vive.Source.load "../../surface/tests/collections/direct/vector.vive"
  let vec ← IO.ofExcept (Owners.Words.verifyFiles files "roundtrip")
  let original := vec.image.product.unit
  let wrong := original.definitions.map fun text =>
    if (text.splitOn "vv_buffer_reserve(").length > 1 then text.replace "sizeof(uint64_t)" "sizeof(uint8_t)" else text
  let inv := Vive.Core.Native.MappedC.Bodies.unitInventory vec.image.selected.target {original with definitions := wrong}
  if (Vive.Compiler.Rendered.Owners.inspect inv ("roundtrip",vec.image.public_.adapter.target)).isOk then
    throwError "accepted an undersized vector reservation through a callee"

run_cmd
  let source ← IO.ofExcept (Vive.Compiler.fromSource "pub domain Digit = 0..=9
pub record Box x:Digit derive copy forget
arithmetic trap
fn make(x:word):Box => Box(Digit(x))
pub fn run(x:word):Box
  old := make(x)
  return Box(old.x + 1)")
  let (graph,_) ← IO.ofExcept (source.prepareRoots "run")
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph "run" "" false)
  let u ← IO.ofExcept l.render
  let sym := l.toModule.symbol "run"
  let read := Vive.Core.Native.MappedC.Bodies.Faults.inspect graph "run" sym
  let _ ← IO.ofExcept (read u)
  for x in [8,9,10] do
    let inputs := Vive.C.Mapped.Body.put (fun _ => none) 0 (.word x)
    let state := Vive.C.Mapped.Body.invoke backing u.definitions sym inputs 40
      (types := Vive.C.Mapped.Body.products u.declarations)
    match state with
    | .returned true s =>
      unless x == 8 && s 1 == some (.product [.word 9]) do throwError "wrong Box result"
    | .trapped => if x == 8 then throwError "unexpected negative status"
    | _ => throwError "lost a worker exit"
  let defs := u.definitions.map (·.replace "if (status < 0) goto F0;" "if (status < 0) goto L1;")
  if (read {u with definitions := defs}).isOk then throwError "fault entered the success path"
  let decls := u.declarations.map (·.replace "void drop_2(type_2 *p) {" "void drop_2(type_2 *p) { p->f0 = 1;")
  if (read {u with declarations := decls}).isOk then throwError "accepted a write during passive cleanup"

run_cmd
  let source ← IO.ofExcept (Vive.Compiler.fromSource "pub domain Small = 0..=3
pub record Box value:Small derive copy forget
arithmetic trap
fn plus(val x y:Small):Box => Box(x + y)
pub fn twice(val x:Small):Box => plus(x,x)")
  let (graph,_) ← IO.ofExcept (source.prepareRoots "twice")
  let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare graph "twice" "" false)
  let u ← IO.ofExcept l.render
  let read := Vive.Core.Native.MappedC.Bodies.Faults.inspect graph "twice" (l.toModule.symbol "twice")
  let _ ← IO.ofExcept (read u)
  let actual := "vv_arg_address(VV_LITERAL(uint64_t){ s2 })"
  for wrong in ["&s2",actual.replace "uint64_t" "uint32_t"] do
    let defs := u.definitions.map (·.replace actual wrong)
    if (read {u with definitions := defs}).isOk then throwError "accepted aliased or mistyped argument copies"

run_cmd
  for mode in ["checked","trap"] do
    let source ← IO.ofExcept (Vive.Compiler.fromSource ("pub domain S = -9..=9
pub record Pair left right:S derive copy forget
pub record State pair:Pair ready:bool derive copy forget
arithmetic " ++ mode ++ "
fn mutate(val value:Pair, val amount:S):Pair
  value.left = value.left + amount
  return value
pub fn change(val value:State, val amount:S):State
  saved := value
  value.pair = mutate(value.pair, amount)
  value.pair = Pair(value.pair.left, saved.pair.right)
  return value"))
    let (g,_) ← IO.ofExcept (source.prepareRoots "change")
    let l ← IO.ofExcept (Vive.Core.Native.Lowering.prepare g "change" "" false)
    let req : Vive.Compiler.Rendered.Request := {symbol := "vive_entry"}
    let product ← IO.ofExcept (req.emit source "change")
    let inspect := Vive.Compiler.Rendered.Aggregates.Incoming.read g l.graph "change"
    let _ ← IO.ofExcept (inspect product)
    for wrong in ["s4.f1","s6","(*a0).f0"] do
      let defs := product.unit.definitions.map (·.replace "s4.f0" wrong)
      let altered := {product.unit with definitions := defs}
      if (inspect {product with unit := altered}).isOk then throwError "accepted an edit to another cell"

end ViveChecks.Mapped
