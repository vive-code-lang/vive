-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Rust.Primitive
import Vive.Core.Optimize.TerminalWords

/-! Rust entry and worker signatures, return values and call writebacks. -/
namespace Vive.Core.Rust

private def tuple (xs : List String) : String := match xs with
  | [x] => x
  | _ => "(" ++ String.intercalate ", " xs ++ ")"

structure Worker where
  decl : Proc
  symbol : String
  writebacks : List Nat
  octets : Option String
  generic : Bool

abbrev Workers := List Worker

/-- An ordinary return restores the callee's formals on either edge, in actual argument order. -/
def call (workers : Workers) (name : String) (args : List Nat)
    (windows : List CallWindow := []) (refused : String := "") : Result String := do
  let some worker := workers.find? (·.decl.name == name)
    | throw s!"missing borrowed Rust worker '{name}'"
  let narrowed := fun j => windows.any (·.position == j)
  let children := windows.map fun w =>
    let parent := s!"v{args[w.position]!}"
    let child := s!"child{w.position}"
    let range := s!"{parent}.get({arg w.start} as usize..).and_then(|tail| tail.get(..{arg w.count} as usize))"
    -- The reference keeps the parent address for an empty child.
    s!"let Some({child}) = {range} else " ++ "{ " ++ refused ++ " }; " ++
      s!"let {child} = if {child}.is_empty() " ++ "{ &" ++ parent ++ "[..0] } else { " ++ child ++ " };"
  let inputs := (worker.decl.args.zip args).zipIdx.filterMap fun ((s,i),j) =>
    if s.live then some (if narrowed j then s!"child{j}" else s!"v{i}") else none
  let returned := worker.writebacks.map fun j => if narrowed j then "_" else s!"r{j}"
  let invoke := "let " ++ tuple ("ok" :: returned) ++ " = " ++ worker.symbol ++ (if worker.generic then "::<H>" else "") ++ "(" ++ String.intercalate ", " inputs ++ ");"
  let writes := worker.writebacks.filterMap fun j =>
    let i := args[j]!
    if narrowed j || (args.drop (j+1)).contains i then none else some s!"v{i} = r{j};"
  return String.intercalate " " (children ++ invoke :: writes)

def argumentTypes (decl : Proc) (values : Values) : Result (List String) := do
  unless decl.locals.all (fun s => s.ty == .word || s.ty == .boolean || (s.ty matches .host _) || s.ty == .bytes || values.types.contains s.ty) do
    throw "borrowed Rust export needs word or initialized immutable byte locals"
  decl.args.mapM fun s => match s.ty with
    | .boolean => pure "bool"
    | .word => pure "u64"
    | .host h => pure (HostView.Rust.ty h)
    | t@(.named ..) => if values.types.contains t then pure (values.name t) else throw "unsupported Rust argument"
    | .owner => do
      unless s.live && decl.liveOnExit true s && decl.liveOnExit false s do
        throw "borrowed Rust workers must retain an incoming owner on both exits"
      return "&'call [u64]"
    | .bytes | .span => do
      unless s.live || (s.ty == .bytes && s.loanFrom.isSome) do throw "borrowed Rust workers need a live input or rooted byte result"
      return if s.ty == .bytes then "&'call [u8]" else "&'call [u64]"
    | _ => throw "borrowed Rust export takes words and shared word or byte views"

/-- The two declared exits determine the Rust carrier independently of the
    operations or input types of the procedure. -/
inductive EntryResults where
  | success (slots : List Nat)
  | both (slots : List Nat)
  | separate (yes no : List Nat)

def EntryResults.make (decl : Proc) (outputs : List (Slot × Nat)) : Result EntryResults := do
  for (s,_) in outputs do
    unless decl.liveOnExit true s || decl.liveOnExit false s do
      throw s!"Rust entry result '{s.name}' must be live on an exit"
  let slots := fun ok => outputs.filterMap fun (s,i) => if decl.liveOnExit ok s then some i else none
  let yes := slots true
  let no := slots false
  if no.isEmpty then return .success yes
  if no == yes then return .both yes
  return .separate yes no

def EntryResults.slots : EntryResults → Bool → List Nat
  | .success slots, ok => if ok then slots else []
  | .both slots, _ => slots
  | .separate yes no, ok => if ok then yes else no

def EntryResults.type (results : EntryResults) (types : List String) : String :=
  let fields := fun (slots : List Nat) => slots.map (types[·]!)
  match results with
  | .success slots => "Option<" ++ tuple (fields slots) ++ ">"
  | .both slots => tuple ("bool" :: fields slots)
  | .separate yes no => "Result<" ++ tuple (fields yes) ++ ", " ++ tuple (fields no) ++ ">"

inductive Function where
  | entry (results : EntryResults)
  | worker (callee : Worker)

def Function.observed : Function → Bool → List Nat
  | .entry results, ok => results.slots ok
  | .worker callee, _ => callee.writebacks

def Function.returnValue : Function → Bool → List String → String
  | .entry (.success _), true, words => "Some(" ++ tuple words ++ ")"
  | .entry (.success _), false, _ => "None"
  | .entry (.separate ..), ok, words => (if ok then "Ok(" else "Err(") ++ tuple words ++ ")"
  | .entry (.both _), ok, words | .worker _, ok, words => tuple (toString ok :: words)

def Function.result (fn : Function) (ok : Bool) : String :=
  fn.returnValue ok ((fn.observed ok).map fun i => s!"v{i}")

def Function.returnExit (fn : Function) (exit : TerminalWords.Exit) : String :=
  "return " ++ fn.returnValue exit.ok (exit.words.map arg) ++ ";"

def Function.signature (fn : Function) (decl : Proc) (types : List String) (schema : List Record) : String :=
  let formals : List String := (decl.args.zip types).zipIdx.filterMap fun ((s,ty),i) =>
    if !s.live then none else
    let ty := if s.ty.isHostBorrow && (fn matches .worker _) then s!"Option<{ty}>" else ty
    some s!"mut v{i}: {ty}"
  let (name,ty) : String × String := match fn with
    | .entry results => ("pub fn evaluate", results.type types)
    | .worker callee => ("fn " ++ callee.symbol, tuple ("bool" :: callee.writebacks.map fun i =>
      if decl.args[i]!.ty.isHostBorrow then s!"Option<{types[i]!}>" else types[i]!))
  let generic := !schema.isEmpty
  name ++ (if generic then "<'call,H:Host>(" else "<'call>(") ++ String.intercalate ", " formals ++ ") -> " ++ ty ++
    (if generic then HostView.Rust.bounds schema else "") ++ " {"

def Function.locals (fn : Function) (decl : Proc) (values : Values) : List String :=
  decl.slots.zipIdx.filterMap fun (s,i) =>
    if i < decl.args.length && s.live then
      if s.ty.isHostBorrow && (fn matches .entry ..) then some s!"let mut v{i} = Some(v{i});" else none
    else if values.types.contains s.ty then some s!"let mut v{i}: {values.name s.ty} = Default::default();"
    else if s.ty == .boolean then some s!"let mut v{i} = false;"
    else if let .host h := s.ty then some s!"let mut v{i}: Option<{HostView.Rust.ty h}> = None;"
    else if let some literal := s.byteLiteral then
      some (s!"let mut v{i}: &[u8] = &[" ++ String.intercalate ", " (literal.data.toList.map toString) ++ "];")
    else if let some (.input src) := s.byteSource then some s!"let v{i}: &[u8] = v{src};"
    else if s.ty == .bytes then some s!"let mut v{i}: &'call [u8] = &[];"
    else some s!"let mut v{i}: u64 = 0;"

def Function.table : Function → Option String
  | .entry _ => none
  | .worker w => w.octets

end Vive.Core.Rust
