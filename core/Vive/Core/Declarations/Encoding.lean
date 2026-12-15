-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Interface
import Vive.JsonOutput.Value

/-! JSON representation shared by declaration queries and saved provider interfaces. -/
namespace Vive.Core.Declarations

open JsonOutput (Value Encode encode object)

private def unary (kind : String) (element : Value) : Value :=
  object [("kind", encode kind), ("element", element)]

def typeJsonAs (label : String → String) (t : Ty) : Value := match t with
  | .host (.record name) => object [("kind", .string "host-record"), ("name", encode (label name))]
  | .host (.slice elem) => unary "host-slice" (typeJsonAs label (.host elem.type))
  | .var name => object [("kind", .string "parameter"), ("name", encode name)]
  | .integer (.fixed name rep) =>
    object [("kind", .string "domain"), ("name", encode (label name)), ("storage", encode rep.spelling)]
  | .integer (.interval name lo hi) =>
    object [("kind", .string "domain"), ("name", encode (label name)), ("bounds", encode (lo,hi))]
  | .named "mutslice" [e] => unary "mutslice" (typeJsonAs label e)
  | .named name args => object [("kind", .string "nominal"), ("name", encode (label name)),
      ("arguments", .array (args.map (typeJsonAs label)))]
  | .view w e => unary (if w then "mutview" else "view") (typeJsonAs label e)
  | .array n e => object [("kind", .string "array"), ("count", encode n), ("element", typeJsonAs label e)]
  | .arrayPrefix n e => object [("kind", .string "arrayPrefix"), ("count", encode n), ("element", typeJsonAs label e)]
  | .buf e => unary "buffer" (typeJsonAs label e)
  | .slots e => unary "slots" (typeJsonAs label e)
  | .destinations e => unary "destinations" (typeJsonAs label e)
  | .destination e => unary "destination" (typeJsonAs label e)
  | .cell e => unary "cell" (typeJsonAs label e)
  | .compact e => unary "compact" (typeJsonAs label e)
  | .ref e => unary "ref" (typeJsonAs label e)
  | .slice e => unary "slice" (typeJsonAs label e)
  | .packedBytes w (.packet name) =>
    object [("kind", encode ((if w then "mutbytes" else "bytes") ++ "<" ++ label name.val ++ ">"))]
  | .host .text | .boolean | .word | .octet | .integer (.structural _) | .fp _ | .owner | .span | .bytes | .mutbytes | .packedBytes .. =>
    object [("kind", encode t.spelling)]
decreasing_by
  · cases elem <;> simp [HostView.Element.type]
  all_goals decreasing_tactic

def typeJson := typeJsonAs id

private instance : Encode Ty := ⟨typeJson⟩

private def optional [Encode α] (name : String) (value : Option α) : List (String × Value) :=
  value.toList.map fun v => (name, encode v)

instance : Encode Formal := ⟨fun f => object <|
  [("name", encode f.name), ("ty", encode f.ty), ("entry", encode f.entry),
   ("ok", encode f.ok), ("err", encode f.err), ("loanFrom", encode f.loanFrom)] ++
  optional "loanFromAny" f.loanFromAny? ++ optional "pairedFrom" f.pairedFrom? ++
  optional "valueInput" f.valueInput?⟩

private def describeUse (label : String → String) (explain withCall : Bool) (use : Requirements.Use) : Value :=
  let fields := match use.selectedBody with
    | some app => ("kind", encode "selectedCall") :: application app
    | none => match use.goal with
      | .property kind t => [("kind", encode kind.name), ("type", typeJsonAs label t)]
      | .integerLimit ty limit => ("type", typeJsonAs label ty) :: match limit with
        | .width => [("kind", encode "integerWidth")]
        | .unrestricted => [("kind", encode "integerBits")]
        | .operand n => [("kind", encode "integerOperand"), ("value", encode n)]
        | .stored n => [("kind", encode "integerValue"), ("value", encode n)]
      | .bytePlain t => [("kind", encode "bytePlain"), ("type", typeJsonAs label t)]
      | .binding app => ("kind", encode "binding") :: application app "method"
      | .restricted app policy =>
        let bound := match policy with
          | .deadlockFree => [("kind", encode "deadlockFree")]
          | .allows ps => [("kind", encode "permitted"),("permissions",encode (ps.map Effects.Permit.spelling))]
        bound ++ application app
      | .isolated app => ("kind", encode "isolated") :: application app
      | .workerSafe app => ("kind", encode "workerSafe") :: application app
      | .sharedBank app i => ("kind", encode "sharedBank") :: application app ++ [("position", encode i)]
      | .disposeOnFault app t => [("kind", encode "dispose"), ("type", typeJsonAs label t),
          ("ifFault", object (application app))]
  object (fields ++ (if explain then [("operation", encode use.origin.describe), ("location", encode use.location)] else []))
where
  application (app : ProcInstance) (key := "procedure") : List (String × Value) :=
    if withCall then [(key, encode app.name), ("types", .array (app.types.map (typeJsonAs label)))] else []

def requirementAs (label : String → String) (explain : Bool) (use : Requirements.Use) :=
  describeUse label explain true use

/-- The enclosing method application supplies the name and the type tuple. -/
def applicationRequirement (u : Requirements.Use) : Value :=
  match u.goal with
  | .disposeOnFault _ (.var n) => object [("kind", encode "disposeOnFault"),("parameter",encode n)]
  -- Admission reduces structural disposal to parameters. Any remaining
  -- resident has no implicit disposer, even if its name is private.
  | .disposeOnFault .. => object [("kind",encode "faultFree")]
  | _ => describeUse id false false u

/-- An unconditional sharing duty subsumes the caller's condition. -/
def applicationRequirements (uses : List Requirements.Use) (forwarded : List InputDuty) : List Value :=
  let duties := uses.map applicationRequirement
  if forwarded.isEmpty then duties else
  let shared := uses.filterMap fun u => match u.goal with
    | .sharedBank _ i => some i | _ => none
  let required := forwarded.filterMap fun
    | .ownerRead none i => some i | _ => none
  let read := fun (kind : String) (input position : Nat) => some <| object [
    ("kind",encode kind),("position",encode position),("ifReadOnly",encode input)]
  duties ++ forwarded.filterMap fun
    | .sharedBank input position =>
      if shared.contains position then none else some <| object [
        ("kind",encode "sharedBank"),("position",encode position),("ifShared",encode input)]
    | .readOnly input position => read "readOnly" input position
    | .ownerRead (some input) position =>
      if required.contains position then none else read "ownerRead" input position
    | .ownerRead none position => some <| object [("kind",encode "ownerRead"),("position",encode position)]

def requirement := requirementAs id

instance : Encode ReceiverBinding := ⟨fun b => object
  [("receiver", encode b.receiver), ("keyParams", encode b.keyParams), ("orderParams", encode b.orderParams)]⟩

instance : Encode Procedure := ⟨fun p => object <|
  [("name", encode p.name), ("params", encode p.params), ("keyParams", encode p.keyParams),
   ("orderParams", encode p.orderParams), ("formals", encode p.formals)] ++
  (if p.floatParams.isEmpty then [] else
    [("finiteDomains", object (p.floatParams.map fun n => (n,encode (floatPrecisions.map (·.spelling)))))]) ++
  (if p.deadlockFree then [("deadlockFree",encode true)] else []) ++
  (if p.spawn then [("effects",encode ["spawn"])] else []) ++
  optional "methodBindings" p.methodBindings? ++
  optional "interface" (p.interfaceMember?.map fun m =>
    object [("name",encode m.protocol),("method",encode m.name),("associated",encode (p.params.drop 1))]) ++
  optional "methodFamilies" p.methodFamilies? ++
  optional "methodReceiverBindings" p.methodReceiverBindings? ++
  (if p.defaultOverrides.isEmpty then [] else [("defaultOverrides", encode p.defaultOverrides)]) ++
  (if p.requirements.isEmpty then [] else [("requirements", .array (p.requirements.map (requirement p.explainRequirements)))])⟩

private def fieldJson (ty : Ty → Value) (f : ReadableField) :=
  object [("name", encode f.name), ("ty", ty f.ty)]

instance : Encode ReadableField := ⟨fieldJson typeJson⟩

instance : Encode StorageAllocator := ⟨fun a =>
  object [("allocate", encode a.allocate), ("release", encode a.release)]⟩

def nominalJsonAs (label : String → String) (n : Nominal) : Value :=
  letI : Encode Ty := ⟨typeJsonAs label⟩
  letI : Encode ReadableField := ⟨fieldJson (typeJsonAs label)⟩
  object <|
    [("name", encode n.name), ("params", encode n.params), ("resource", encode n.resource),
     ("hostOwned", encode n.hostOwned), ("anchor", encode n.anchor),
     ("constructible", encode n.constructible), ("fields", encode n.fields)] ++
    (if n.reprC then [("repr",encode "C")] else []) ++ optional "alignment" n.alignment ++
    optional "allocator" n.allocator ++ optional "disposer" n.disposer ++
    (if n.openMethods.isEmpty then [] else [("openMethods",encode n.openMethods)]) ++
    (if n.hostView then [("hostView", encode true)] else []) ++
    (if n.alternatives.isEmpty then [] else [("alternatives",.array (n.alternatives.map fun (tag,ts) =>
      object [("name",encode tag),("payload",encode ts)]))]) ++
    (if n.uses.isEmpty then [] else [("derives",encode n.uses)]) ++
    optional "anchorView" n.anchorView? ++ optional "anchorField" n.anchorField? ++
    optional "pairedRoots" n.pairedRoots? ++ optional "pairedFields" n.pairedFields?

instance : Encode Nominal := ⟨nominalJsonAs id⟩

instance : Encode ByteField := ⟨fun f => object
  [("name", encode f.name), ("offsetBytes", encode f.offset.toNat), ("widthBytes", encode f.layout.bytes),
   ("byteOrder", encode (if f.layout == .u8 then none else some (if f.layout.bigEndian then "big" else "little"))),
   ("layout", encode f.layout.spelling)]⟩

instance : Encode ByteFields := ⟨fun layout => object
  [("name", encode layout.name), ("sizeBytes", encode layout.extent.toNat), ("fields", encode layout.fields)]⟩

instance : Encode Interface := ⟨fun i => object <|
  [("procedures", encode i.procedures), ("nominals", encode i.nominals)] ++
    (if i.byteLayouts.isEmpty then [] else [("byteLayouts", encode i.byteLayouts)])⟩

end Vive.Core.Declarations
