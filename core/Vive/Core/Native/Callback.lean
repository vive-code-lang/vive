-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.CSignatures
import Vive.Core.Native.Emitter

namespace Vive.Core.Native

structure CallbackAdapter where
  definition : String := ""
  setup : List String := []
  arguments : List String := []
  fault : List String := []
  deriving Inhabited

/-- One C trampoline per concrete driver. Its stack context borrows the
    selected Vive receiver. A fault is sticky because the worker may have
    unwound that receiver. C cannot turn a fault into an ordinary return. -/
def Emitter.callbackAdapter (e : Emitter) (target stem context : String) : CallbackAdapter := Id.run do
  let d := (e.graph.proceduresByName.get! target).decl
  let inputs := e.inputs.getD target []
  let fault := e.faulty.contains target
  let banks := e.frames.banked target
  let symbol := e.toModule.symbol e.proc.decl.name ++ "_callback"
  let tag := "struct " ++ symbol ++ "_context"
  let local_ := stem ++ "ctx"
  let stateType := e.layout.ctype d.args.head!.ty ++ (if inputs.contains 0 then "" else " *")
  let actual := if inputs.contains 0 == e.valueInputs.contains 0 then context
    else if inputs.contains 0 then "*" ++ context else "&" ++ context
  let mut fields := [stateType ++ " state;"]
  let mut init := [".state = " ++ actual]
  let mut setup := #["  " ++ tag ++ " *ctx = (" ++ tag ++ " *)raw;"]
  let mut after := #[]
  let mut params := #["void *raw"]
  let mut args := #["ctx->state"]
  if fault then
    fields := fields ++ ["bool fault;"]
    setup := setup.push "  if (ctx->fault) return false;"
    after := after.push "  if (status < 0) { ctx->fault = true; return false; }"
  if banks then
    fields := fields ++ ["struct vive_row *row;"]
    init := init ++ [".row = banks[0]"]
    let n := d.args.length-1
    if n > 0 then
      setup := setup.push (s!"  struct vive_row rows[{n}] = " ++ "{0};")
      setup := setup.push s!"  vive_init_private(rows, {n});"
      after := (e.frames.dispose target "rows" 1 n).toArray ++ after
    let rows := "ctx->row" :: (List.range n).map fun i => s!"&rows[{i}]"
    setup := setup.push ("  struct vive_row *banks[] = {" ++ String.intercalate ", " rows ++ "};")
    args := #["banks"] ++ args
  if e.fpEnvironment && !e.proc.decl.foreignMode.lendsControls then
    fields := fields ++ ["vv_ieee_control env;"]
    init := init ++ [".env = " ++ stem ++ "env"]
    setup := setup ++ #["  vv_ieee_control saved = vv_ieee_save();", "  vv_ieee_restore(ctx->env);"]
    after := #["  vv_ieee_restore(saved);"] ++ after
  for (s,i) in d.args.tail!.zipIdx 1 do
    let name := "v" ++ toString i
    let arg := "a" ++ toString i
    let ty := e.layout.ctype s.ty
    let shape := Foreign.methodParam (s.ty,s.methodMode)
    let types := foreignArguments shape
    params := params ++ (types.zipWith (fun t n => t ++ " " ++ n) [arg,arg ++ "_len"]).toArray
    if !s.live then
      setup := setup.push ("  " ++ ty ++ " " ++ name ++ ";")
      args := args.push ("&" ++ name)
      let yes := d.liveOnExit true s
      let no := d.liveOnExit false s
      if yes || no then
        let guard_ := if yes && no then "" else if yes then "if (status) " else "if (!status) "
        after := after.push ("  " ++ guard_ ++ "*" ++ arg ++ " = " ++ name ++ ";")
    else if shape matches .objectEdit _ then
      args := args.push (if inputs.contains i then "*" ++ arg else arg)
    else
      let view := s.ty.isByteView || (shape matches .objectSlice _ | .objectView _)
      if view then
        let data := if shape matches .objectView _ then "(uint8_t *)" ++ arg else arg
        setup := setup.push ("  " ++ ty ++ " " ++ name ++ " = {" ++ data ++ ", " ++ arg ++ "_len};")
      args := args.push ((if inputs.contains i then "" else "&") ++ if view then name else arg)
  let call := e.toModule.symbol target ++ "(" ++ String.intercalate ", " args.toList ++ ")"
  let code := [tag ++ " { " ++ String.intercalate " " fields ++ " };",
      "static bool " ++ symbol ++ "(" ++ HostABI.cParameters params.toList ++ ") {"] ++
      setup.toList ++ ["  int status = " ++ call ++ ";"] ++ after.toList ++ ["  return status;", "}", ""]
  return {
    definition := String.intercalate "\n" code
    setup := ["  " ++ tag ++ " " ++ local_ ++ " = {" ++ String.intercalate ", " init ++ "};"]
    arguments := [symbol,"&" ++ local_]
    fault := if fault then ["  if (" ++ local_ ++ ".fault) return -1;"] else []
  }

end Vive.Core.Native
