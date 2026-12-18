-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic
import Vive.Source.Line
import Vive.Source.Call
import Vive.Text.Scan

namespace Vive.Source.Targets

/-- An explicit receiver selection carries the site for diagnostics. -/
abbrev Methods := Std.HashMap String (String × Line)

private def marker := "#`worker_"

/-- A resolved call carries the worker directly through lowering.
    The marker cannot be written as a source identifier. Quote an
    embedded '<' so a file path cannot begin an application. The
    leading '%' distinguishes encoded keys from literal paths. -/
def bound (target : String) :=
  let text := if target.front == '%' || target.contains '<' then
      "%" ++ (target.replace "%" "%25").replace "<" "%3C"
    else target
  marker ++ text

def bound? (n : String) : Option String := do
  guard (n.front == marker.front && n.extract 0 marker.endPos == marker)
  let text := n.extract marker.endPos n.endPos
  if text.front == '%' then return ((text.drop 1).replace "%3C" "<").replace "%25" "%"
  return text

/-- Core callees are bare procedure names, optionally followed by type arguments. -/
def name (word : String) := Text.before word '<'

/-- The extracted name already ends at the first byte of the suffix. -/
@[inline] def withName (word key replacement : String) :=
  if key.endPos == word.endPos then replacement
  else if replacement == key then word
  else replacement ++ word.extract key.endPos word.endPos

@[inline] def mapName [Monad m] (resolve : String → m String) (word : String) : m String := do
  let key := name word
  return withName word key (← resolve key)

/-- The store supplies the handler's leading roles. The first coordinate
    is an index, a cut or the start of a pair of ranges. -/
inductive HandlerKind where
  | edit | split | ranges | window

def HandlerKind.roles : HandlerKind → Nat | .edit | .window => 1 | _ => 2
def HandlerKind.extraBounds : HandlerKind → Nat | .ranges => 3 | .window => 1 | _ => 0

def handlerVerbs : List (String × HandlerKind) :=
  [("edit.call",.edit),("split.call",.split),("ranges.call",.ranges)]

/-- Core spells out the offset and count of a single mutable child. -/
@[inline] def storageHandler? (op : String) : Option HandlerKind :=
  if op == "window.call" then some .window else handlerVerbs.lookup op

def storageHandler (op : String) := (storageHandler? op).isSome

/-- These source forms can unwind the current frame. -/
def unwindSite : Instruction → Bool
  | .invoke _ | .supplied _ => true
  | .text ws => match (statement ws).2 with
    | ["fault"] | "match" :: "call" :: _ => true
    | op :: _ => Call.direct op || storageHandler op || op == "dispatch" || op == "taildispatch"
    | [] => false

/-- Positions in an instruction after its optional source label is removed. -/
def indices : List String → List Nat
  | "fork" :: _ | "bind" :: _ => [1,2]
  | "match" :: "call" :: _ => [2]
  | body@("parallel" :: _) => 1 :: (body.zipIdx.filterMap fun (t,i) => if t == "|" then some (i+1) else none)
  | "dispatch" :: _ :: "in" :: targets => List.range' 3 (targets.idxOf "with")
  | "taildispatch" :: _ :: "in" :: targets => List.range' 3 (targets.idxOf "->")
  | op :: _ => if Call.direct op || storageHandler op then [1] else []
  | [] => []

/-- Consume the next target while reading operands in order. -/
@[inline] def consume (positions : List Nat) (i : Nat) : Bool × List Nat :=
  match positions with
  | j :: rest => if j == i then (true,rest) else (false,positions)
  | [] => (false,[])

@[inline] def selected (words : List String) (project : String → α) : List α :=
  let body := (statement words).2
  match indices body with
  | [] => []
  | [i] => (body[i]?.map project).toList
  | positions =>
    let args := body.toArray
    positions.filterMap fun i => args[i]?.map project

/-- Resolve just the target operands. A slot, label, field or type argument can
    legitimately share its spelling with an unrelated function. -/
def mapApplications [Monad m] (words : List String) (resolve : String → m String) : m (List String) := do
  let (label,body) := statement words
  let targets := indices body
  if targets.isEmpty then return words
  let op :: args := body | return words
  let rest ← operands 1 targets [] args
  return (label.map (· ++ ":")).toList ++ op :: rest
where
  /-- Target positions increase strictly. Keep the untouched suffix of the row. -/
  @[specialize] operands (i : Nat) (targets : List Nat) (out args : List String) : m (List String) :=
    match targets,args with
    | [], _ | _, [] => pure (out.reverseAux args)
    | _ :: _, arg :: rest => do
      let (hit,later) := consume targets i
      let next := fun value => operands (i+1) later (value :: out) rest
      if hit then resolve arg >>= next else next arg

def mapM [Monad m] (words : List String) (resolve : String → m String) : m (List String) :=
  mapApplications words (mapName resolve)

@[inline] def ofInstructionAs (project : String → α) : Instruction → List α
  | .invoke call => [project call.target]
  | .supplied call => [project call.target]
  | .text words => selected words project

def ofInstruction (ins : Instruction) := ofInstructionAs name ins

def mapInstruction [Monad m] (ins : Instruction) (resolve : String → m String) : m Instruction := do
  match ins with
  | .invoke c => return .invoke {c with target := ← mapName resolve c.target}
  | .supplied c => return .supplied {c with target := ← mapName resolve c.target}
  | .text words => return .text (← mapM words resolve)

end Vive.Source.Targets
