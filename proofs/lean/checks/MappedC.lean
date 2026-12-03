-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.ABI.Mapped.Bodies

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

run_cmd
  let files ← Vive.Source.load (dir ++ "/members.vive")
  let binding ← IO.FS.readFile (dir ++ "/members.c-host")
  for style in [true,false] do
    let checked ← IO.ofExcept (Bodies.certifyFiles files binding "inspect" "vive_inspect" style)
    let code := checked.captured.issued
    let image := code.result.image
    let header ← IO.FS.readFile "../../core/runtime/vive_core.h"
    for clang in [true,false] do
      let some rt := Vive.C.Views.Runtime.inspect? clang header | throwError "missing range helper"
      let checks : List (Int × UInt64 × UInt64 × Bool) := [
        (0,0,4112,true), (1,0,4112,false), (-1,8192,4112,false), (2^62,8192,4112,false),
        (1,8192,4112,true), (1,8192,4104,style), (1,8192,8200,style)]
      for (n,ptr,dst,ok) in checks do
        let actual := evaluate image.wrapper.footprints (rt.library.link .specified) (heap n ptr dst) image.wrapper.checks.sequence
        unless actual == some ok do throwError "incorrect mapped extent or sibling alias decision"
    let valid := fun text => (Vive.Core.Native.MappedC.inspect code.graph.records code.binding code.proc
      code.product.symbol style text).isOk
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
        ("vv_p_1(&s11, &s12)", "vv_p_1(&s11, &s13)")] do
      let changed := code.product.unit.definitions.map (·.replace before after_)
      if (Vive.Core.Native.MappedC.Bodies.inspect code.graph code.binding changed "inspect"
          code.wrapper.call.target).isOk then throwError "accepted a changed member or worker call"

end ViveChecks.Mapped
