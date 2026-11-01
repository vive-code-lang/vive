import Vive.SourceFiles
import Vive.Frontend.Model
import Vive.RustControl

/-! Read-only Rust host leaves. One call-scoped region, scalar-only
exports, checked with Core's shared elaborator. Safe Rust enforces lifetimes;
this is not the owned-buffer model's correspondence theorem. -/
namespace Vive.RustHost
open Vive Vive.Language Vive.Frontend
inductive Ty where
  | vacant | word | boolean | text | view (name : String) | slice (element : Ty)
  deriving DecidableEq, Repr
abbrev Ctx := List Ty
abbrev Schema := List (String × List (String × Ty))
inductive Op where
  | scalar (op : System.Op)
  | field (dst src : Nat) (record member : String)
  | length (dst src : Nat) | get (dst src : Nat) (index : System.Arg)
  | textEq (a b : Nat) | boolXor (dst a b : Nat) | boolEq (a b : Nat)
  | boolSet (dst : Nat) (value : Bool) | boolWord (dst src : Nat)
  deriving Repr
private def argOK (t : Ctx) : System.Arg → Bool
  | .lit _ => true | .reg i => t[i]? == some .word
private def put (t : Ctx) (i : Nat) (ty : Ty) : Option Ctx := do
  let _ ← t[i]?; return t.set i ty
private def one (t : Option Ctx) : Option (Option Ctx × Option Ctx) := t.map fun u => (some u, none)
private def scalar (t : Ctx) : System.Op → Option (Option Ctx × Option Ctx)
  | .set d a | .ctz d a => if argOK t a then one (put t d .word) else none
  | .bin _ d a b => if argOK t a && argOK t b then one (put t d .word) else none
  | .test _ a b => if argOK t a && argOK t b then some (some t,some t) else none
  | .clear d => one (put t d .vacant)
  | _ => none
def rule (s : Schema) (op : Op) (t : Ctx) : Option (Option Ctx × Option Ctx) := do
  match op with
  | .scalar op => scalar t op
  | .field d src record member =>
    if t[src]? != some (.view record) then none else one (put t d (← (← s.lookup record).lookup member))
  | .length d src => match ← t[src]? with
    | .slice _ => one (put t d .word) | _ => none
  | .get d src i => match ← t[src]? with
    | .slice ty => if argOK t i then return (some (← put t d ty),some t) else none
    | _ => none
  | .textEq a b => if t[a]? == some .text && t[b]? == some .text then return (some t,some t) else none
  | .boolEq a b => if t[a]? == some .boolean && t[b]? == some .boolean then return (some t,some t) else none
  | .boolXor d a b => if t[a]? == some .boolean && t[b]? == some .boolean then one (put t d .boolean) else none
  | .boolSet d _ => one (put t d .boolean)
  | .boolWord d src => if t[src]? == some .boolean then one (put t d .word) else none
def fits (a b : Ctx) := a.length == b.length && (a.zip b).all fun (x,y) => y == .vacant || x == y
def rules (s : Schema) : Rules Ctx Op Unit := ⟨rule s,fun _ _ => none,fun _ _ _ => none,fits⟩
private def parseTy (s : String) : Ty :=
  if s == "word" then .word else if s == "bool" then .boolean else if s == "str" then .text
  else if s.startsWith "slice." then .slice (if s.drop 6 == "str" then .text else .view (s.drop 6))
  else .view s
private def binding (s : String) : Result (String × Ty) := do
  match s.splitOn ":" with
  | [n] => return (← SourceSlots.identifier n,.vacant)
  | [n,t] => return (← SourceSlots.identifier n,parseTy t)
  | _ => throw "invalid host binding"
private def signature (s : SignatureNames) : Result (Signature Ctx) := do
  let xs ← s.entry.mapM binding
  let names := xs.map Prod.fst
  unless names.Nodup do throw "duplicate host slot"
  let exit := fun tokens => do
    let fields ← tokens.mapM binding
    unless (fields.map Prod.fst).Nodup do throw "duplicate host result slot"
    for (name,_) in fields do discard <| nameIndex "result" name names
    return names.map fun n => (fields.lookup n).getD .vacant
  return ⟨names,xs.map Prod.snd,(← exit s.success,← exit s.failure)⟩
private def primitive (names ts : List String) : Result Op := do
  let slot := fun n => nameIndex "slot" n names
  match ts with
  | ["field",d,s,f] =>
    let [r,m] := f.splitOn "." | throw "field needs Type.member"
    return .field (← slot d) (← slot s) r m
  | ["len",d,s] => return .length (← slot d) (← slot s)
  | ["get",d,s,i] => return .get (← slot d) (← slot s) (← wordArg names i)
  | ["str-eq",a,b] => return .textEq (← slot a) (← slot b)
  | ["bool-eq",a,b] => return .boolEq (← slot a) (← slot b)
  | ["bool-xor",d,a,b] => return .boolXor (← slot d) (← slot a) (← slot b)
  | ["bool-word",d,s] => return .boolWord (← slot d) (← slot s)
  | ["bool-set",d,v] =>
    unless v == "true" || v == "false" do throw "expected bool literal"
    return .boolSet (← slot d) (v == "true")
  | _ => return .scalar (← systemPrimitive names ts)
private def resolver : Resolver Ctx Op Unit :=
  ⟨signature,primitive,fun _ _ => throw "host leaves cannot call or fork",fun _ => (),fun _ => 0⟩
private def parseModules (modules : List Source.Module) : Result (Schema × Document) := do
  let mut schema : Schema := []
  let mut sources := []
  for module in modules do
    let mut declarations := #[]
    for d in module.declarations do
      match d.header.words with
      | "host" :: name :: fs =>
        discard <| SourceSlots.identifier name
        if (schema.lookup name).isSome then throw "duplicate host type"
        let fs ← fs.mapM binding
        unless (fs.map Prod.fst).Nodup do throw "duplicate field"
        schema := schema ++ [(name, fs)]
      | _ => declarations := declarations.push d
    sources := {module with declarations} :: sources
  return (schema, ← Frontend.linkModules sources.reverse)

private def word : System.Arg → String
  | .lit n => s!"{n}u64" | .reg i => s!"v{i}"
private def borrowed : Ty → Bool
  | .view _ | .slice _ | .text => true | _ => false
private def encodedName (name : String) : String :=
  String.intercalate "_" (name.toList.map fun c => toString c.toNat)
private def rustName (name : String) : String :=
  let reserved := ["_", "as", "async", "await", "become", "box", "break", "const", "continue",
    "crate", "do", "dyn", "else", "enum", "extern", "false", "final", "fn", "for", "gen", "if",
    "impl", "in", "let", "loop", "macro", "match", "mod", "move", "mut", "override", "priv",
    "pub", "ref", "return", "safe", "self", "Self", "static", "struct", "super", "trait", "true",
    "try", "type", "typeof", "union", "unsafe", "unsized", "use", "virtual", "where", "while", "yield"]
  if name.startsWith "ViveEsc_" || reserved.contains name ||
      !name.toList.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '_')) then
    "ViveEsc_" ++ encodedName name
  else name
private def accessor (s : Schema) (record member : String) : String :=
  let preferred := fun r m => rustName (r.toLower ++ "_" ++ m)
  let candidate := preferred record member
  let count := s.foldl (fun n (r,fs) => n + (fs.filter fun (m,_) => preferred r m == candidate).length) 0
  if count == 1 then candidate else "ViveEsc_" ++ encodedName record ++ "__" ++ encodedName member
private def known (schema : Schema) : Ty → Bool
  | .view name | .slice (.view name) => (schema.lookup name).isSome
  | .slice .text | .vacant | .word | .boolean | .text => true
  | _ => false
private def value (i : Nat) (t : Ty) := if borrowed t then s!"v{i}.unwrap()" else s!"v{i}"
private def rustTy : Ty → String
  | .word => "u64" | .boolean => "bool" | .text => "&'call str"
  | .view n => s!"&'call H::{rustName n}" | .slice (.view n) => s!"&'call [H::{rustName n}]"
  | .slice .text => "&'call [String]" | _ => "()"
private def assign (d : Nat) (t : Ty) (x : String) := s!"v{d} = " ++ (if borrowed t then s!"Some({x})" else x) ++ ";"
private def expression (ctx : Ctx) (s : Schema) (pc yes no : Nat) (op : Op) : Result String := do
  let branch := fun x => s!"if {x} " ++ "{ " ++ RustControl.edge pc yes ++ " } else { " ++ RustControl.edge pc no ++ " }"
  let next := fun x => x ++ " " ++ RustControl.edge pc yes
  let readVal := fun i => value i (ctx[i]?.getD .vacant)
  match op with
  | .field d src r m =>
    let some t := (s.lookup r).bind (·.lookup m) | throw "unknown field"
    return next (assign d t s!"H::{accessor s r m}({readVal src})")
  | .length d src => return next (assign d .word s!"{readVal src}.len() as u64")
  | .get d src i =>
    let some (.slice t) := ctx[src]? | throw "get requires a slice"
    let x := if t == .text then "item.as_str()" else "item"
    return s!"if let Some(item) = {readVal src}.get({word i} as usize) " ++ "{ " ++ assign d t x ++ " " ++ RustControl.edge pc yes ++ " } else { " ++ RustControl.edge pc no ++ " }"
  | .textEq a b | .boolEq a b => return branch s!"{readVal a} == {readVal b}"
  | .boolXor d a b => return next (assign d .boolean s!"{readVal a} ^ {readVal b}")
  | .boolSet d v => return next (assign d .boolean (if v then "true" else "false"))
  | .boolWord d src => return next (assign d .word s!"u64::from({readVal src})")
  | .scalar (.set d a) => return next (assign d .word (word a))
  | .scalar (.ctz d a) => return next (assign d .word s!"{word a}.trailing_zeros() as u64")
  | .scalar (.bin f d a b) =>
    let x := word a; let y := word b
    let z := match f with
      | .add => s!"{x}.wrapping_add({y})" | .sub => s!"{x}.wrapping_sub({y})" | .mul => s!"{x}.wrapping_mul({y})"
      | .band => s!"{x} & {y}" | .bor => s!"{x} | {y}" | .xor => s!"{x} ^ {y}" | .shl => s!"{x}.wrapping_shl({y} as u32)" | .shr => s!"{x}.wrapping_shr({y} as u32)"
      | .mulHi => s!"((({x} as u128) * ({y} as u128)) >> 64) as u64"
      | .order => "if " ++ x ++ " < " ++ y ++ " { 0 } else if " ++ x ++ " == " ++ y ++ " { 1 } else { 2 }"
      | .ashr width => s!"({x} as i{width.bits}).wrapping_shr({y} as u32) as u64"
    return next (assign d .word z)
  | .scalar (.test cmp a b) =>
    let sign := match cmp with | .eq => "==" | .lt => "<" | .le => "<="
    return branch s!"{word a} {sign} {word b}"
  | .scalar (.clear d) => return next (if borrowed (ctx[d]?.getD .vacant) then s!"v{d} = None;" else "")
  | _ => throw "unsupported host operation"
private def successors : Instr Op Unit → List Nat
  | .prim _ a b => [a,b] | .jump a => [a] | _ => []
private def emit (s : Schema) (p : Compiled (rules s)) (name : String) : Result String := do
  let id ← nameIndex "procedure" name p.names
  let some f := p.core[id]? | throw "missing procedure"
  p.checkHostEntry id f.entry.length
  unless s.all (fun (_,fields) => fields.all (fun (_,t) => t != .vacant && known s t)) &&
      (f.entry ++ f.exits.1 ++ f.exits.2).all (known s) do
    throw "host types must refer to declared records, supported slices or scalars"
  unless f.exits.1 == f.exits.2 do throw "host exits must match"
  unless f.exits.1.all (fun t => t == .vacant || t == .word || t == .boolean) do throw "borrowed host values cannot escape as results"
  let mut lines := ["// Generated from checked call-scoped Vive host IR.","#[cfg(not(target_pointer_width = \"64\"))] compile_error!(\"requires 64-bit target\");","pub trait Host {"]
  for (name,fs) in s do
    lines := lines ++ [s!"type {rustName name};"]
    for (m,t) in fs do
      lines := lines ++ [s!"fn {accessor s name m}<'call>(x: &'call Self::{rustName name}) -> {(rustTy t).replace "H::" "Self::"};"]
  lines := lines ++ ["}","#[allow(unused_assignments, unused_labels, unused_variables)]","#[inline(always)]"]
  let args := f.entry.zipIdx.filterMap fun (t,i) => if t == .vacant then none else some s!"a{i}: {rustTy t}"
  let outs := f.exits.1.zipIdx.filterMap fun (t,i) => if t == .vacant then none else some (t,i)
  let bounds := if s.isEmpty then "" else " where " ++ String.intercalate ", " (s.map fun (n,_) => s!"H::{rustName n}: 'call")
  lines := lines ++ [s!"pub fn evaluate<'call,H:Host>({String.intercalate ", " args}) -> (" ++ String.intercalate ", " ("bool" :: outs.map (fun x => rustTy x.1)) ++ ")" ++ bounds ++ " {"]
  for i in [:f.entry.length] do
    let kinds := (f.entry[i]?.toList ++ f.blocks.filterMap (fun (t,_) => t[i]?)).filter (· != .vacant)
    let t := kinds.headD .word
    unless kinds.all (· == t) do throw s!"host slot {i} changes type"
    let present := f.entry[i]?.getD .vacant != .vacant
    let init := if present then s!"a{i}" else if borrowed t then "None" else if t == .boolean then "false" else "0"
    let init := if present && borrowed t then s!"Some({init})" else init
    let storage := if borrowed t then s!"Option<{rustTy t}>" else rustTy t
    lines := lines ++ [s!"let mut v{i}: {storage} = {init};"]
  let code ← f.blocks.zipIdx.mapM fun ((ctx,ins),pc) => do
    match ins with
    | .prim op yes no => expression ctx s pc yes no op
    | .jump dest => pure (RustControl.edge pc dest)
    | .ret ok => pure ("return (" ++ String.intercalate ", " ((if ok then "true" else "false") :: outs.map (fun (_,i) => s!"v{i}")) ++ ");")
    | _ => throw "host leaves cannot call, fork or observe external branch state"
  let body ← RustControl.emit (f.blocks.map fun (_,ins) => successors ins) code
  return String.intercalate "\n" (lines ++ [body,"}"])
/-- Select read-only Rust leaves by the host types in their declared ABI.
    Ordinary Core workers can share the same file or import graph. -/
def splitModules (modules : List Source.Module) : List Source.Module × List Source.Module := Id.run do
  let types := modules.flatMap fun m => m.declarations.toList.filterMap fun d =>
    match d.words with | "host" :: name :: _ => some name | _ => none
  let hostType := fun (t : String) => types.contains t || t == "str" || t == "bool" || t.startsWith "slice."
  let isHost := fun (d : Source.Declaration) => d.words.head? == some "host" || d.procedure.any (fun p =>
    p.frame.formals.any (fun f => f.type.any hostType) ||
    (p.frame.ok.fields ++ p.frame.err.fields).any (fun f => (f.splitOn ":")[1]?.any hostType))
  return (modules.map fun m => {m with declarations := m.declarations.filter isHost},
          modules.map fun m => {m with declarations := m.declarations.filter (!isHost ·)})

def prepareModules (modules : List Source.Module) : Result (List String × (String → Result String)) := do
  let (s,doc) ← parseModules modules
  let p ← Frontend.elaborate (rules s) (fun _ => resolver) doc
  return (p.names, emit s p)

def prepare (source : String) : Result (String → Result String) := do
  return (← prepareModules [← Source.parse source]).2

def compile (source name : String) : Result String := do
  (← prepare source) name
end Vive.RustHost
