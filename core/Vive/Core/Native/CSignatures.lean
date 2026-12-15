import Vive.Analysis.Unique
import Vive.Identifier
import Vive.Identifier.Fresh
import Vive.Core.IR.RecordIndex
import Vive.Core.Native.HostABI.Carriers

/-! C parameter lists and declarations shared by native workers and host wrappers. -/
namespace Vive.Core.Native

/-- Use (void) for a C11 prototype with no parameters. -/
def HostABI.cParameters (parameters : List String) : String :=
  if parameters.isEmpty then "void" else String.intercalate ", " parameters

/-- The compiler resolves these symbols within a single native link. -/
def HostABI.hidden (declaration : String) : String :=
  "#if defined(__GNUC__) && !defined(_WIN32)\n__attribute__((visibility(\"hidden\")))\n#endif\n" ++ declaration

/-- A native build may ask its compiler to specialize a definition.
    Keep the public declaration and the mandatory baseline independent of the target list. -/
def HostABI.specialize (signature : String) : String :=
  "#if defined(VIVE_TARGET_CLONES) && !defined(VIVE_DISABLE_ASM)\n" ++
  "__attribute__((target_clones(VIVE_TARGET_CLONES, \"default\")))\n#endif\n" ++ signature

private def recordTag (symbol : String) (position : Nat) : String :=
  s!"vv_foreign_{symbol}_out{position}"

def foreignField (name : String) (index : Nat) : String :=
  if Identifier.valid name then "out_" ++ name else "out" ++ toString index

def loanElement (t : Ty) : String :=
  if t == .bytes then "struct vv_bytes"
  else if HostABI.isState t then "struct " ++ HostABI.stateCarrier t
  else objectName t

def foreignObjectType (param : Foreign.Param) (symbol : String := "") (position : Nat := 0)
    (find : String → Option Record := fun _ => none) : String :=
  match param with
  | .wordIn | .wordOut => "uint64_t"
  | .objectEdit t =>
      if Foreign.isStore t then "struct " ++ HostABI.stateLoan t
      else if Foreign.privateObject find t then "struct " ++ HostABI.Snapshot.loan t
      else objectName t
  | .objectOut (.ref t) =>
    if (Foreign.privateCarrier? find (.ref t, .output)).isSome then
      "struct " ++ HostABI.Snapshot.reader t
    else "const " ++ loanElement t ++ " *"
  | .objectOut (.slice t) => "const " ++ loanElement t ++ " *"
  | .objectSlice t => loanElement t
  | .objectView t | .objectIn t | .objectOut t | .objectRef t => objectName t
  | .ownerRead t => "struct " ++ HostABI.Snapshot.reader t
  | .ownerIn t => "struct " ++ HostABI.transferName t
  | .ownerOut t => HostABI.ownerResultName t
  | .bufferIn | .bufferOut => "vv_buffer"
  | .readBytes => "vv_bytes"
  | .writeBytes => "vv_mutbytes"
  | .recordOut _ => "struct " ++ recordTag symbol position
  | .callback _ => "void *"

/-- The same C types are used in provider prototypes and callback definitions. -/
def foreignArguments (p : Foreign.Param) (symbol := "") (i := 0) (find : String → Option Record := fun _ => none) : List String :=
  let ty := foreignObjectType p symbol i find
  match p with
  | .wordIn | .objectIn _ | .bufferIn | .ownerIn _ | .ownerRead _ => [ty]
  | .objectRef _ => ["const " ++ ty ++ " *"]
  | .objectView _ => [ty ++ " *", "size_t"]
  | .objectSlice _ => ["const " ++ ty ++ " *", "size_t"]
  | .objectOut (.slice _) => [ty ++ "*", "size_t *"]
  | .wordOut | .objectEdit _ | .objectOut _ | .ownerOut _ | .bufferOut | .recordOut _ => [ty ++ " *"]
  | .readBytes => ["const uint8_t *", "size_t"]
  | .writeBytes => ["uint8_t *", "size_t"]
  | .callback _ => [ty]

@[inline] private def functionPointer (role : Ty × MethodMode → Foreign.Param) (slots : MethodSlots)
    (binder ctx : String) (find : String → Option Record := fun _ => none) : Object.Callback :=
  ⟨binder,ctx :: slots.flatMap fun slot => foreignArguments (role slot) (find := find)⟩

private def Object.Callback.declaration (m : Object.Callback) :=
  Object.Callback.result ++ " (*" ++ m.name ++ ")(" ++ HostABI.cParameters m.arguments ++ ")"

def methodWord (s : Ty × MethodMode) :=
  (match s.2 with | .input => "i" | .output => "o" | .edit => "e") ++ Naming.typeLabel s.1

def methodKey (slots : MethodSlots) :=
  slots.foldl (fun out slot => Identifier.appendComponent out (methodWord slot)) ""

def interfaceKey (name : String) (methods : List (String × MethodSlots)) :=
  methods.foldl (fun out (member,slots) =>
    Identifier.appendComponent (Identifier.appendComponent out member) (methodKey slots))
    (Identifier.appendComponent "VV_INTERFACE_" name)

private def guardKey (kind name : String) (labels : List String) :=
  labels.foldl Identifier.appendComponent (Identifier.appendComponent kind name)

def recordGuard := guardKey "VV_DEFINED_"

/-- A host chooses how to bind each name. Keep the two macro parameters
    distinct from every method token, including names such as VV_HOST. -/
private def methodList (name : String) (methods : List (String × MethodSlots)) : String :=
  let visit := "VV_VISIT"
  let host := "VV_HOST"
  let (visit,host) := if methods.any (fun (m,_) => m == visit || m == host) then
    let names := Std.HashMap.ofList methods
    (Identifier.fresh names 'X' visit,Identifier.fresh names 'X' host)
  else (visit,host)
  let entries := methods.map fun (member, _) => s!"{visit}({host}, {member})"
  s!"#define VV_METHODS_{name}({visit}, {host}) " ++ String.intercalate ", " entries

/-- Project logical outputs before a slice is split into an address and count. -/
private def callbackResult (find : String → Option Record) (t : Ty) : String :=
  let param := Foreign.tableParam find (t, .output)
  match param with
  | .ownerOut (.buf _) => HostABI.ownerResultName t ++ "::owner_type"
  | .ownerOut (.slots _) => "::vive::slot_state"
  | .ownerOut _ => HostABI.Snapshot.cppType t true
  | .objectOut (.slice elem) => "::std::span<const " ++ loanElement elem ++ ">"
  | .objectOut (.ref _) =>
    if let some elem := Foreign.privateCarrier? find (t, .output) then
      HostABI.Snapshot.cppReader elem
    else foreignObjectType param (find := find)
  | _ => foreignObjectType param (find := find)

private def cppKeywords := C.keywordTable
  ["alignas", "alignof", "and", "and_eq", "asm", "bitand", "bitor",
    "bool", "catch", "char8_t", "char16_t", "char32_t", "class", "compl", "concept",
    "const_cast", "consteval", "constexpr", "constinit", "co_await", "co_return",
    "co_yield", "decltype", "delete", "dynamic_cast", "explicit", "export", "false",
    "friend", "mutable", "namespace", "new", "noexcept", "not", "not_eq", "nullptr",
    "operator", "or", "or_eq", "private", "protected", "public", "reinterpret_cast",
    "requires", "static_assert", "static_cast", "template", "this", "thread_local",
    "throw", "true", "try", "typeid", "typename", "using", "virtual", "wchar_t",
    "xor", "xor_eq"]

/-- C macros and keywords cannot name C++ members. Explicit method pointers
    remain available when a host cannot use the interface's spelling. -/
def cppMember (member : String) : Bool :=
  Foreign.isCSymbol member && !"__".isPrefixOf member && !cppKeywords.get.val member

/-- Keep the qualified field name and, when requested, its checked C spelling.
    Double underscores are reserved by C++. -/
def memberLabels (s : String) (source : Bool) : String × Option C.Objects.Label :=
  let exposed := Naming.exposed s
  if exposed.front == '_' || Text.hasPair exposed '_' then
    (s.foldl (fun out c => out.push 'x' ++ String.mk (Nat.toDigits 16 c.toNat)) "field_0",none)
  else
    let bare := source && !cppKeywords.get.val s && s.any Char.isLower && !generated s && !s.endsWith "_t" &&
      !["typeof", "typeof_unqual", "linux", "unix", "errno", "stdin", "stdout", "stderr"].contains s
    ("field_" ++ exposed,if bare then C.Objects.Label.read? s else none)
where
  generated (name : String) := match name.front with
    | 'f' => "field_".isPrefixOf name || (name != "f" && (name.toSubstring.drop 1).all Char.isDigit)
    | 'v' => "vv_".isPrefixOf name
    | 'V' => "VV_".isPrefixOf name || "VIVE_".isPrefixOf name
    | _ => false

/-- The surrounding guard already requires the C++20 ownership interface. -/
private def cppValueAlias? (ty : Ty) : Option String := do
  let .named name [] := ty | none
  guard (Naming.literalTag name && cppMember name && name.front != '_' &&
    !Text.hasPair name '_' && !["typeof", "typeof_unqual"].contains name)
  return "\n#if defined(VIVE_CPP_NAMES) && !defined(" ++ name ++ ")\n" ++
    "namespace vive::types { using " ++ name ++ " = ::vv_val_" ++ name ++ "; }\n#endif"

private def memberBindings (name : String) (methods : List (String × MethodSlots)) : List String :=
  let members := methods.map Prod.fst
  if members.isEmpty || !members.all cppMember then [] else
    let available := members.map fun member =>
      if member == "typeof" then "!defined(typeof) && (!defined(__GNUC__) || defined(__STRICT_ANSI__))"
      else "!defined(" ++ member ++ ")"
    let pointers := members.map ("&H::" ++ ·)
    ["#if " ++ String.intercalate " && " available,
     "template<> struct vive::methods<" ++ name ++ "> {",
     -- The nested class retains access when the host befriends this interface.
     "  template<class H> struct named : ::vive::borrowed::detail::members<" ++
       String.intercalate ", " pointers ++ "> {};",
     "};", "#endif"]

/-- The C++ callback sees one logical input for each pointer/count pair.
    An array reference keeps the element type and its const qualification. -/
private def callbackInput (find : String → Option Record) (input : Foreign.Param) : String :=
  match input with
  | .readBytes => "const uint8_t (&)[]"
  | .writeBytes => "uint8_t (&)[]"
  | .objectSlice _ => "const " ++ foreignObjectType input ++ " (&)[]"
  | .objectView _ => foreignObjectType input ++ " (&)[]"
  | _ => String.intercalate ", " (foreignArguments input (find := find))

/-- A bound entry has no fresh method output. A non-callable marker
    keeps the positions of methods implemented by the host. -/
private def inputSignature (find : String → Option Record) (slots : MethodSlots) : String :=
  if slots.any (·.2 == .output) then "void" else
    let args := slots.map fun slot => callbackInput find (Foreign.tableParam find slot)
    "void(" ++ HostABI.cParameters args ++ ")"

private def hostMethods (find : String → Option Record) (name : String) (methods : List (String × MethodSlots))
    (values : List String) : String :=
  let aliases := methods.map fun (member, slots) =>
    let fields := slots.filterMap fun (t, mode) =>
      if mode == .output then some (callbackResult find t) else none
    let result := match fields with
      | [] => "void"
      | [a] => a
      | [a,b] => s!"::std::pair<{a}, {b}>"
      | xs => "::std::tuple<" ++ String.intercalate ", " xs ++ ">"
    s!"  using call_{member} = {result};"
  -- A single-method table already records its signature on the receiver.
  let bindings := if methods.length < 2 then [] else
    let types := methods.map fun (_,slots) => inputSignature find slots
    if types.all (· == "void") then [] else
      ["template<> struct vive::borrowed::detail::member_inputs<" ++ name ++
       "> : ::vive::borrowed::detail::signatures<" ++ String.intercalate ", " types ++ "> {};"]
  HostABI.wrappedDeclarations <|
    values ++ ["template<> struct vive::returns<" ++ name ++ "> {"] ++ aliases ++ ["};"] ++
    bindings ++ memberBindings name methods

/-- Several slots can need the same declaration. Keep its first occurrence. -/
@[inline] def slotDeclarations [BEq α] [Hashable α] [LawfulBEq α]
    (slots : MethodSlots) (emit : Ty × MethodMode → Option α) : List α :=
  Analysis.unique ((Analysis.unique slots).filterMap emit)

/-- A callback table has its own namespace even when a product's name ends in `_vtable`. -/
def tableName (object : String) := "vv_table_" ++ object

@[inline] def receiverFields (table : String) (field : String → String → α) :=
  [field "state" "const void *",field "vtable" ("const " ++ table ++ " *")]

def interfaceDeclaration (records : List Record) (l : Layout) (name : String) (methods : List (String × MethodSlots))
    (header : Bool) : String × Option String × Object.Members :=
  let find := (RecordIndex.forMethods records methods).val
  let inputs := match methods with
    | [(_, slots)] =>
      let sig := inputSignature find slots
      if sig == "void" then [] else ["#ifdef __cplusplus", "  using vv_inputs = " ++ sig ++ ";", "#endif"]
    | _ => []
  let table := tableName name
  let callbacks := methods.map fun (member,slots) =>
    functionPointer (Foreign.tableParam find) slots ("call_" ++ member) "const void *" find
  let fields := callbacks.map fun m => "  " ++ m.declaration ++ ";"
  -- If two generated headers disagree on slot order or type, C should
  -- diagnose conflicting typedefs instead of silently reusing the first.
  -- A nominal slot can name a C product in one table and a private
  -- carrier in another. Record those positions alongside the signature.
  let slots := methods.flatMap Prod.snd
  let identity := Analysis.Indexed.foldl slots name fun out i slot =>
    if (Foreign.privateCarrier? find slot).isNone then out else
      out ++ (if slot.1 matches .ref _ then ".read" else ".") ++ toString i
  let guard_ := interfaceKey identity methods
  let owners := slotDeclarations slots fun slot =>
    if Foreign.takesOwner find slot || Foreign.givesOwner find slot then some slot.1 else none
  let plain := HostABI.bufferVisibility records l owners
  let shared := if owners.isEmpty then [] else
    let objects := owners.filter (fun t => !Foreign.isStore t)
    [HostABI.hostInclude, HostABI.wrappedDeclarations []] ++
      (HostABI.Snapshot.carriers l objects fun _ => true).map (·.text)
  let loan := fun (slot : Ty × MethodMode) =>
    if Foreign.isStore slot.1 then some ("struct " ++ HostABI.stateLoan slot.1 ++ ";")
    else if slot.1 == .slice .bytes then some "struct vv_bytes;"
    else if Foreign.sharedInterface find slot.1 then
      let elem := match slot.1 with | .ref t | .slice t => t | t => t
      some s!"typedef struct {objectName elem} {objectName elem};"
    else if let some t := Foreign.privateCarrier? find slot then
      some (HostABI.Snapshot.forward l t (slot.2 == .edit))
    else (Foreign.receiverStore? slot).map fun t => "struct " ++ HostABI.stateCarrier t ++ ";"
  let forward := slotDeclarations slots fun slot =>
    if Foreign.takesOwner find slot then HostABI.transferDeclaration? plain l slot.1
    else if Foreign.givesOwner find slot then HostABI.transferDeclaration? plain l slot.1 true
    else (loan slot).map fun text => (text,[])
  -- Two headers can expose different names for one canonical table.
  -- Its carriers have their own guards. Keep their aliases visible in both.
  let body := String.intercalate "\n" <| shared ++ forward.map Prod.fst ++
    ["#ifndef " ++ guard_,"#define " ++ guard_,"typedef struct {"] ++ fields ++
    ["} " ++ table ++ ";", "typedef struct " ++ name ++ " {"] ++ inputs ++
    (receiverFields table fun label ty => "  " ++ ty ++ label ++ ";") ++
    ["} " ++ name ++ ";", "#endif"]
  let extra := if header then
    let values := owners.filterMap cppValueAlias?
    some (String.intercalate "\n" ["#ifndef VV_METHODS_" ++ name,methodList name methods,
      hostMethods find name methods values,"#endif"])
    else none
  (body,extra,.table callbacks (forward.flatMap Prod.snd))

private def foreignParams (symbol : String) (params : List Foreign.Param) : String :=
  HostABI.cParameters (params.mapIdx fun i p =>
    if let .callback slots := p then
      [(functionPointer Foreign.methodParam slots "" "void *").declaration, "void *"]
    else foreignArguments p symbol i).flatten

private def recordDefinitions (symbol : String) (params : List Foreign.Param) : String :=
  Analysis.Indexed.foldl params "" fun out i p =>
    if let .recordOut fields := p then
      let tag := recordTag symbol i
      let names := fields.mapIdx fun n name => foreignField name n
      -- Equal declarations share their definition. Different layouts for the same
      -- tag must also be diagnosed when separately issued headers meet in C.
      let guardName := recordGuard tag names
      let members := names.map fun n => "  uint64_t " ++ n ++ ";"
      out ++ String.intercalate "\n" (["#ifndef " ++ guardName, "#define " ++ guardName, "struct " ++ tag ++ " {"] ++
        members ++ ["};", "#endif", ""])
    else out

/-- Host-supplied functions share one C namespace across exported roots. -/
inductive Provider where
  | call (params : List Foreign.Param)
  | header
  | allocate
  | release
  | dispose (words : Nat)
  | cleanup (words : Nat)
  deriving BEq

def Provider.ofCall (d : Proc) (ps : List Foreign.Param) : Provider :=
  if d.cCall?.isSome then .header else .call ps

def Provider.params : Provider → List Foreign.Param
  | .call ps => ps
  | _ => []

def Provider.disposer (binding : String) (arity : Nat) : String × Provider :=
  let abi := if (StorageProvider.worker? binding).isSome then Provider.cleanup arity else Provider.dispose arity
  (StorageProvider.symbol binding, abi)

def Layout.storageProviders (l : Layout) : List (String × Provider) :=
  let pools := l.allocators.flatMap fun (_, a) => [(a.allocate, Provider.allocate), (a.release, Provider.release)]
  let drops := l.disposers.map fun (name, n) => Provider.disposer name n
  (pools ++ drops).eraseDups

private def Provider.signature (symbol : String) : Provider → Option (String × String)
  | .call ps => some ("bool", foreignParams symbol ps)
  | .header => none
  | .allocate => some ("void *", "size_t bytes, size_t alignment")
  | .release => some ("void", "void *data")
  | .cleanup n => some ("bool", HostABI.cParameters (List.replicate n "uint64_t"))
  | .dispose n => some ("void", HostABI.cParameters (List.replicate n "uint64_t"))

private def prototype (symbol : String) (provider : Provider) :=
  match provider.signature symbol with
  | some (result,args) =>
    let decl := s!"extern {result} {symbol}({args});"
    if provider matches .cleanup _ then HostABI.hidden decl else decl
  | none => s!"/* {symbol} is supplied by the native header. */"

def foreignDeclaration (symbol : String) (provider : Provider) : String :=
  recordDefinitions symbol provider.params ++ prototype symbol provider

def parameterWord : Foreign.Param → String
  | .wordIn => "w" | .wordOut => "W" | .bufferIn => "b" | .bufferOut => "B"
  | .readBytes => "s" | .writeBytes => "S"
  | .recordOut fields => "R" ++ Identifier.sequence fields
  | .ownerRead t => "l" ++ Naming.typeLabel t
  | .ownerIn t => "t" ++ Naming.typeLabel t
  | .ownerOut t => "T" ++ Naming.typeLabel t
  | .objectEdit t => "e" ++ Naming.typeLabel t
  | .objectIn t => "i" ++ Naming.typeLabel t
  | .objectOut t => "o" ++ Naming.typeLabel t
  | .objectRef t => "r" ++ Naming.typeLabel t
  | .objectView t => "V" ++ Naming.typeLabel t
  | .objectSlice t => "v" ++ Naming.typeLabel t
  | .callback slots => "c" ++ methodKey slots

def Provider.words : Provider → List String
  | .call ps => "call" :: ps.map parameterWord
  | .header => ["header"]
  | .allocate => ["alloc"]
  | .release => ["free"]
  | .dispose n => ["dispose", toString n]
  | .cleanup n => ["cleanup", toString n]

private def guardName := guardKey "VV_PROVIDER_"

def providerKey (symbol : String) (provider : Provider) := guardName symbol provider.words

/-- The guard and the package linker use the same sequence of parameter roles. -/
@[inline] def prototypeWithRoles (symbol : String) (provider : Provider) : String × List String :=
  if provider == .header then (prototype symbol provider, []) else
  let roles := provider.words
  let key := guardName symbol roles
  let text := recordDefinitions symbol provider.params ++ s!"#ifndef {key}\n#define {key}\n{prototype symbol provider}\n#endif"
  (text, roles)

def foreignPrototype (symbol : String) (provider : Provider) : String :=
  (prototypeWithRoles symbol provider).1

def foreignPrototypes (providers : List (String × Provider)) : List String :=
  providers.map fun (name, shape) => foreignPrototype name shape

def foreignTypeCheck (symbol : String) (provider : Provider) : String :=
  match provider.signature symbol with
  | none => prototype symbol provider
  | some (result,args) => recordDefinitions symbol provider.params ++
      s!"_Static_assert(_Generic(&{symbol}, {result} (*)({args}): 1, default: 0), \"incompatible Vive provider {symbol}\");"

/-- Keep user headers outside the linkage block so they may contain C++ templates. -/
def HostABI.cLinkage (decls : String) : String :=
  "#ifdef __cplusplus\nextern \"C\" {\n#endif\n" ++ decls ++ "\n#ifdef __cplusplus\n}\n#endif\n"

def HostABI.resultGuard := "VV_HOST_TYPES"

def HostABI.resultIncludes := s!"#ifndef {HostABI.resultGuard}\n#define {HostABI.resultGuard}\n" ++
  "#ifndef __cplusplus\n#include <assert.h>\n#include <stdalign.h>\n#include <stdbool.h>\n#endif\n" ++
  "#include <stddef.h>\n#include <stdint.h>\n#endif\n"

def providerHeaderStart (symbol : String) : String :=
  s!"/* Vive foreign providers for {symbol} */\n"

/-- Buffers and tables of borrowed byte rows use runtime descriptors. -/
def providerSection (providers : List (String × Provider)) (prototypes : List String) : String :=
  let descriptors := providers.any fun (_,provider) => provider.params.any fun
    | .bufferIn | .bufferOut | .objectSlice .bytes => true
    | .callback slots => slots.any (·.1 == .slice .bytes)
    | _ => false
  let includes := if descriptors then HostABI.hostInclude ++ "\n" else ""
  if providers.isEmpty then "" else
    includes ++ HostABI.cLinkage (String.intercalate "\n" prototypes)

def providerDeclarations (providers : List (String × Provider)) :=
  providerSection providers (foreignPrototypes providers)

def providerHeader? (symbol : String) (providers : List (String × Provider))
    (objects : List String := []) : Option String := do
  let records := providers.filter fun
    | (_, .call ps) => ps.any fun p => (p matches .recordOut _ | .callback _) || p.objectType?.isSome
    | (_, .header) => false
    | _ => true
  guard (!records.isEmpty)
  return providerHeaderStart symbol ++ HostABI.resultIncludes ++ String.join (objects.map (· ++ "\n")) ++ providerDeclarations records

/-- Local worker names leave the external provider visible. -/
def foreignLocalPrefix (symbol : String) : String :=
  if symbol.front == 'a' then "b" else "a"

/-- A function parameter must also leave every typedef used by a cast visible. -/
def providerBinder (d : Proc) (symbol : String) : String := Id.run do
  let stem := foreignLocalPrefix ((Foreign.HeaderRead.parse? symbol).map Prod.snd |>.getD symbol)
  let some abi := d.cCall? | return stem
  let mut width := 0
  let avoid := fun (base : String) =>
    if stem.isPrefixOf base then ((base.toList.drop 1).takeWhile (· == '_')).length.succ else 0
  for hint in abi.inputs do
    match hint with
    | .ptr base _ | .lenptr base | .data base _ | .fnptr base | .outMember base _
    | .cell (.pointer base _) _ | .cell (.scalar base) _
    | .address (.pointer base _) | .address (.scalar base) => width := max width (avoid base)
    | .arg | .address .native | .cell .native _ => pure ()
  return stem ++ String.mk (List.replicate width '_')

end Vive.Core.Native
