-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.FrameSyntax
import Vive.Source.Module
import Vive.Source.Call

namespace Vive.Frontend.Layouts

open Source (Formal Signature)

/-- Resolve named layouts in their defining file. Hidden fields receive an
    internal binding that an instruction in another file cannot spell. -/
def frames (modules : List Source.Module) : Except String (List FrameSyntax.Frame) := do
  let mut frames := []
  for m in modules do
    for d in m.declarations do
      if let "frame" :: name :: fields := d.words then
        if frames.any (fun f : FrameSyntax.Frame => f.name == name) then d.header.problem s!"duplicate frame '{name}'"
        if d.isPrivate then d.header.problem "a frame declares private fields through its layout"
        let f ← (FrameSyntax.declare (m.file.getD "") name fields).mapError fun e => s!"{d.header.location}: {e}"
        let f ← d.body.foldlM (fun f line => (FrameSyntax.clause f line.words).mapError fun e => s!"{line.location}: {e}") f
        f.checkLayouts
        frames := f :: frames
  return frames.reverse

private def nameOf (field : FrameCalls.Slot) (visible : String) :=
  if visible.isEmpty then s!"(private field {field.name})" else field.name

def groups (frames : List FrameSyntax.Frame) (origin : String) (p : Source.Procedure) :
    Except String (Source.Procedure × List (String × String)) := do
  unless p.frame.entry.any (fun f => f matches .group _) ||
      (p.frame.ok.fields ++ p.frame.err.fields).any (·.startsWith "%") do return (p,[])
  let layout ← FrameSyntax.entry frames (p.frame.entry.map (·.entryToken))
  let symbol : FrameCalls.Proc := ⟨p.name,origin,false,layout.slots⟩
  let fields := layout.slots.zip (FrameSyntax.visible frames symbol)
  let names := fields.map fun (f,visible) => (f.name,nameOf f visible)
  let rename := fun token =>
    match token.splitOn ":" with
    | name :: rest => String.intercalate ":" ((names.lookup name |>.getD name) :: rest)
    | [] => token
  let mut entry : List Source.Field := []
  for field in p.frame.entry do
    match field with
    | .slot f => entry := entry ++ [.slot f]
    | .capability token => entry := entry ++ [.capability token]
    | .group token =>
      let members ← FrameSyntax.entry frames [token]
      for (member,state) in members.slots.zip members.tokens do
        let some (name,k) := member.brand | throw "missing layout field"
        let some group := frames.find? (·.name == name) | throw s!"unknown frame '{name}'"
        let some f := group.fields[k]? | throw "missing layout member"
        let kind := match f.kind with | .word => some "word" | .owner => some "owner" | .vacant => none
        let field : Formal := {
          name := (names.lookup f.name).getD f.name, type := kind
          live := state.contains ':', brand := some ⟨name,k,group.origin⟩ }
        entry := entry ++ [.slot field]
  let exit := fun (e : Source.Exit) => do
    let tokens ← e.fields.flatMapM fun token => do
      let ws ← FrameSyntax.exitTokens frames symbol [token]
      if token.startsWith "%" then return (ws.filter (·.contains ':')).map rename
      return ws.map rename
    return {e with fields := tokens}
  let expanded := entry.filterMap fun | .slot f => some f | _ => none
  let requiredReadOnly := p.frame.requiredReadOnly.map fun i =>
    match p.frame.formals[i]? with
    | none => expanded.length
    | some old => (expanded.findIdx? (·.name == old.name)).getD expanded.length
  return ({p with frame := {p.frame with entry,ok := ← exit p.frame.ok,err := ← exit p.frame.err,requiredReadOnly}}, names)

def bindArguments (frames : List FrameSyntax.Frame) (names : List (String × String)) (args : List String) :
    Except String (List String) := args.flatMapM fun token => do
  if token.startsWith "%" then
    return (← FrameSyntax.cutTokens frames [token]).map fun name => (names.lookup name).getD name
  return [token]

def bindWords (frames : List FrameSyntax.Frame) (names : List (String × String)) (words : List String) :
    Except String (List String) := do
  let op :: rest := words | return []
  if ["call","tail","fork","dispatch","taildispatch","parallel"].contains op then
    return op :: (← bindArguments frames names rest)
  return words

def bindingLines (frames : List FrameSyntax.Frame) (names : List (String × String))
    (line : Source.Line) : Except String Source.Line := do
  if let .invoke c := line.content then
    let operands ← c.binding.operands.mapM (bindArguments frames names)
    return {line with content := .invoke {c with binding := {c.binding with operands}}}
  let (label,words) := Source.statement line.words
  let words ← bindWords frames names words
  return {line with content := (label.map (· ++ ":")).toList ++ words}

abbrev Site := String × String
abbrev SlotId := Site × String

abbrev Facts := Std.HashMap SlotId String

def needsType (p : Source.Procedure) := p.frame.entry.any fun
  | .slot f => f.type.isNone && (p.frame.resultType f.name).isNone
  | _ => false

/-- Word/owner and host uses constrain bare formals. Propagate
    their known types across calls, forks, moves and slice reads. -/
def collectFacts (modules : List Source.Module) : Facts := Id.run do
  let mut declarations : Std.HashMap Site Source.Procedure := {}
  let mut publicNames : Std.HashMap String Site := {}
  let mut facts : Std.HashMap SlotId String := {}
  let mut adjacent : Std.HashMap SlotId (List SlotId) := {}
  let mut hostFields : Std.HashMap String String := {}
  let mut hostNames : Std.HashSet String := {}
  let mut elements : Std.HashMap SlotId (List SlotId) := {}
  for m in modules do
    let file := m.file.getD ""
    for d in m.declarations do
      if let "host" :: name :: fields := d.words then
        hostNames := hostNames.insert name
        for field in fields do
          if let [member,ty] := field.splitOn ":" then hostFields := hostFields.insert (name ++ "." ++ member) ty
      let some p := d.procedure | continue
      let name := (p.name.splitOn "<").head!
      let site := (file,name)
      declarations := declarations.insert site p
      unless d.isPrivate do publicNames := publicNames.insert name site
      for f in p.frame.formals do
        if let some type := f.type <|> p.frame.resultType f.name then facts := facts.insert (site,f.name) type
  for m in modules do
    let file := m.file.getD ""
    for d in m.declarations do
      let some p := d.procedure | continue
      let site := (file,(p.name.splitOn "<").head!)
      let formals := p.frame.formals.map (·.name)
      for line in d.body do
        let words := (Source.statement line.words).2
        let args := words.takeWhile fun w => w != "else" && w != "->" && w != "?"
        let hostTypes := match args with
          | ["field",dst,src,path] =>
            (hostFields[path]?.map (dst, ·)).toList ++ ((path.splitOn ".").head?.map (src, ·)).toList
          | ["str-eq",a,b] => [(a,"str"),(b,"str")]
          | ["bool-eq",a,b] => [(a,"bool"),(b,"bool")]
          | ["bool-xor",d,a,b] => [(d,"bool"),(a,"bool"),(b,"bool")]
          | ["bool-set",d,_] => [(d,"bool")]
          | ["bool-word",_,s] => [(s,"bool")]
          | _ => []
        for (name,ty) in hostTypes do
          if formals.contains name && !facts.contains (site,name) then facts := facts.insert (site,name) ty
        if let ["get",dst,src,_] := args then
          elements := elements.alter (site,src) fun ds => some ((site,dst) :: ds.getD [])
        let owners := match args with
          | op :: slot :: _ => match op with
            | "alloc" | "grow" | "release" | "store" | "views" | "owner.new" | "owner.grow"
            | "owner.from" | "owner.store" => [slot]
            | "load" | "owner.load" | "owner.len" => (args[2]?).toList
            | "copy" => slot :: (args[3]?).toList
            | _ => []
          | _ => []
        for name in owners do
          if formals.contains name && !facts.contains (site,name) then facts := facts.insert (site,name) "owner"
        let mut equal := []
        let calls := match args with
          | "call" :: name :: xs | "tail" :: name :: xs => [(name,Source.Call.parse xs)]
          | "fork" :: left :: right :: "with" :: xs =>
            let first := Source.Call.parse ("with" :: xs)
            [(left,first),(right,⟨some (formals.filter (!(first.operands.getD []).contains ·)),[]⟩)]
          | _ => []
        for (raw,call) in calls do
          let name := (raw.splitOn "<").head!
          let target := if declarations.contains (file,name) then some (file,name) else publicNames[name]?
          let some callee := target | continue
          let inputs := declarations[callee]!.frame.formals
          let xs := call.operands.getD (formals.take inputs.length)
          for (x,f) in xs.zip inputs do
            if formals.contains x then equal := ((site,x),(callee,f.name)) :: equal
        if let ["move",x,y] := args then
          if formals.contains x && formals.contains y then equal := ((site,x),(site,y)) :: equal
        for (x,y) in equal do
          adjacent := adjacent.alter x (fun v => some (y :: v.getD []))
          adjacent := adjacent.alter y (fun v => some (x :: v.getD []))
  let mut work := facts.toList
  while !work.isEmpty do
    let (id,type) := work.head!
    work := work.tail!
    if type.startsWith "slice." then
      for other in elements[id]?.getD [] do
        unless facts.contains other do
          let elem := type.drop 6
          facts := facts.insert other elem
          work := (other,elem) :: work
    if !["word","owner","bool","str"].contains type && !hostNames.contains type && !type.startsWith "slice." then continue
    for other in adjacent[id]?.getD [] do
      unless facts.contains other do
        facts := facts.insert other type
        work := (other,type) :: work
  return facts

def annotateField (facts : Facts) (site : Site) : Source.Field → Source.Field
  | .slot f => .slot {f with type := f.type.orElse (fun _ => facts[(site,f.name)]?)}
  | group => group

def annotate (facts : Facts) (path : String) (d : Source.Declaration) : Source.Declaration :=
  match d.procedure with
  | none => d
  | some p =>
    let site := (path,(p.name.splitOn "<").head!)
    let entry := p.frame.entry.map (annotateField facts site)
    {d with procedure := some {p with frame := {p.frame with entry}}}

def annotated (facts : Facts) (m : Source.Module) : Source.Module :=
  {m with declarations := m.declarations.map (annotate facts (m.file.getD ""))}

def infer (modules : List Source.Module) : List Source.Module :=
  if modules.any (fun m => m.declarations.any (fun d => d.procedure.any needsType)) then
    modules.map (annotated (collectFacts modules))
  else modules

def expandDeclaration (schemas : List FrameSyntax.Frame) (file : String) (d : Source.Declaration) :
    Except String Source.Declaration := do
  let some p := d.procedure | return d
  let (p,names) ← (groups schemas file p).mapError fun e => s!"{d.header.location}: {e}"
  return {d with procedure := some p,body := ← d.body.mapM (bindingLines schemas names)}

def expandModule (schemas : List FrameSyntax.Frame) (m : Source.Module) : Except String Source.Module := do
  return {m with declarations := ← m.declarations.mapM (expandDeclaration schemas (m.file.getD ""))}

def resolve (modules : List Source.Module) : Except String (List Source.Module) := do
  let schemas ← frames modules
  let expanded ← if schemas.isEmpty then pure modules else modules.mapM (expandModule schemas)
  return infer expanded

end Vive.Frontend.Layouts
