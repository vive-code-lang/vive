-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.CommandSource
import Vive.Compiler.LocalExports

namespace Vive.Compiler.VTable

open Core

/-- Instantiate the interface with a concrete receiver. Going through an
    ordinary checked call here keeps the implementation body private and
    shares method selection, associated-type checks and frame admission. -/
private def forward (p : Program) (view receiver : Ty) (member name : String) : Result Proc := do
  let some leaf := p.procs.find? (fun d => match d.nativeLeaf with
    | some (.indirect n) => n == member && d.args.head?.any (·.ty == .ref view)
    | _ => false) | throw s!"missing interface procedure '{member}'"
  if leaf.lendsStore || !(Foreign.hostOwners p.records leaf).isEmpty then
    throw s!"'{member}': an owner handle needs a host-supplied table"
  let some binding := p.bindings.find? (fun b =>
    b.origin == leaf.origin && b.target == leaf.name && b.types.head? == some view) |
    throw s!"missing interface binding for '{member}'"
  let args := {leaf.args.head! with ty := .ref receiver} :: leaf.args.tail!
  unless args.all (fun s => s.live || leaf.isFreshSuccessResult s) do
    throw "plugin exports publish fresh outputs on success only"
  let call : Line := {location := leaf.location, resolvedCall := some (receiver :: binding.types.tail!),
                      issuers := (binding.methodIssuer?.map some).toArray,
                      content := .invoke ⟨binding.method,⟨some (args.map (·.name)),[]⟩,.propagate⟩}
  let finish : Line := {location := leaf.location, content := ["return","ok"]}
  return {leaf with name, args, isPrivate := false, nativeLeaf := none, foreignMode := .localCall,
                    body := #[call,finish]}

/-- The public host ABI groups results last and widens a boolean result
    to a word. Adapt it to the table slot without casting function pointers. -/
private def bridge (symbol name : String) (slots : MethodSlots) : String := Id.run do
  let mut params := #["const void *state"]
  let mut inputs := #["state"]
  let mut outputs := #[]
  let mut setup := #[]
  let mut publish := #[]
  for ((ty,mode),i) in slots.zipIdx do
    let arg := "a" ++ toString i
    let types := Native.foreignArguments (Foreign.methodParam (ty,mode))
    let names := [arg,arg ++ "_len"].take types.length
    params := params ++ (types.zipWith (fun t n => t ++ " " ++ n) names).toArray
    if mode != .output then inputs := inputs ++ names.toArray
    else if let .slice elem := ty then
      setup := setup.push s!"  vv_slice {arg}_slice;"
      outputs := outputs.push s!"&{arg}_slice"
      publish := publish.push s!"  *{arg} = (const {Native.loanElement elem} *){arg}_slice.data; *{arg}_len = {arg}_slice.len;"
    else if ty == .boolean then
      setup := setup.push ("  uint64_t " ++ arg ++ "_word;")
      outputs := outputs.push ("&" ++ arg ++ "_word")
      publish := publish.push ("  *" ++ arg ++ " = " ++ arg ++ "_word != 0;")
    else outputs := outputs.push arg
  let call := symbol ++ "(" ++ String.intercalate ", " (inputs ++ outputs).toList ++ ")"
  return String.intercalate "\n" <|
    ["static bool " ++ name ++ "(" ++ Native.HostABI.cParameters params.toList ++ ") {"] ++
    setup.toList ++ ["  if (!" ++ call ++ ") return false;"] ++ publish.toList ++ ["  return true;", "}"]

private structure TableNames where
  symbol : String
  headerGuard : String := "VV_PLUGIN_" ++ symbol
  view : String := symbol ++ "_view"
  state : String := symbol ++ "_state"
  tableType : String := symbol ++ "_type"
  bind : String := symbol ++ "_bind"

private def header (checked : Checked) (view receiver : Ty) (table : TableNames) : Result (String × List String) := do
  let layout ← Native.Layout.qualified checked [view,receiver]
  let args := [view,receiver].map (fun t => ({name := "",ty := .ref t,live := true} : Slot))
  let (objects,_) ← Native.Object.declarations checked layout args.zipIdx
  let v := Native.objectName view
  let callbacks := Native.tableName v
  let r := Native.objectName receiver
  let text := String.intercalate "\n" <| ["#ifndef " ++ table.headerGuard, "#define " ++ table.headerGuard,Native.HostABI.resultIncludes] ++
    objects.map (·.text) ++ [s!"typedef {v} {table.view};", s!"typedef {r} {table.state};",
    s!"typedef {callbacks} {table.tableType};", Native.HostABI.cLinkage s!"extern const {table.tableType} {table.symbol};",
    s!"static inline {table.view} {table.bind}(const {table.state} *state) " ++ "{",
    "  " ++ table.view ++ " view = { state, &" ++ table.symbol ++ " };", "  return view;", "}", "#endif", ""]
  return (text,callbacks :: objects.filterMap (·.name))

private def render (files : Source.Files) (viewSpec receiverSpec symbol : String)
    (options : ExportOptions) (policy : Loops.PolicyFile) : Result (String × String) := do
  Native.HostABI.checkSymbol symbol
  let p := (← Frontend.declarations (← files.modules)).program
  let env := (← files.callScope files.texts.head!.1).nominals
  let view := Ty.named (env.resolve viewSpec) []
  let receiver ← parseTy [] (env.resolve receiverSpec)
  let some d := p.records.find? (fun r => r.name == view.spelling && !r.vtable.isEmpty && !r.isPrivate) |
    throw s!"'{viewSpec}' is not a public open interface"
  let roots ← d.vtable.zipIdx.mapM fun ((member,_),i) => forward p view receiver member (s!"{symbol}_impl{i}")
  let checked ← Core.check {p with procs := roots ++ p.procs}
  ObjectShape.validate checked.records receiver
  let emit ← prepareExports checked options.trusted true [] policy options.optimizer
    (project := fun _ => pure (none,options.cBinding))
  let mut declarations := #[]
  let mut methods := #[]
  let table : TableNames := { symbol }
  let mut reserved := [symbol,table.headerGuard,Native.HostABI.resultGuard,table.view,table.state,table.tableType,table.bind]
  let mut names : Array ExportNames := #[]
  for (proc,(member,slots)) in roots.zip d.vtable do
    let u ← emit proc.name proc.name (.embedded true)
    let name := proc.name ++ "_bridge"
    reserved := name :: reserved
    declarations := (declarations.push u.code).push (bridge proc.name name slots)
    methods := methods.push ("  .call_" ++ member ++ " = " ++ name ++ ",")
    names := names.push (ExportNames.ofExport u)
  let (head,types) ← header checked view receiver table
  let code := String.intercalate "\n" <| [← localHeader names.toList false (types ++ reserved),head] ++ declarations.toList ++
    ["const " ++ table.tableType ++ " " ++ symbol ++ " = {"] ++ methods.toList ++ ["};",""]
  return (head,code)

def exportTable (path view receiver symbol : String) (dest : System.FilePath)
    (flags : List String) : IO UInt32 := do
  try
    let options ← exportOptions [] flags
    let files := (← CommandSource.capture path options.modules).files
    let (head,code) ← IO.ofExcept (render files view receiver symbol options (← loopPolicy))
    IO.FS.createDirAll dest
    IO.FS.writeFile (dest / (symbol ++ ".abi.h")) head
    IO.FS.writeFile (dest / (symbol ++ ".c")) code
    return (0 : UInt32)
  catch err => IO.eprintln s!"{path}: {err}"; return (1 : UInt32)

end Vive.Compiler.VTable
