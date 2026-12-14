import Vive.C.Word
import Vive.Core.Native.Emitter
import Vive.C.Statement

/-! Resolve checked operands to their storage in generated C workers. -/

namespace Vive.Core.Native

def lookupProc (p : Checked) (name : String) : Result CheckedProc := do
  let some proc := p.findProc? name | throw ("unknown procedure: " ++ name)
  return proc

def Emitter.typeAt (e : Emitter) (i : Nat) : Result Ty := do
  let some s := e.slots[i]? | throw s!"invalid native value slot {i}"
  return s.ty

def Emitter.slotName (e : Emitter) (stem : String) (i : Nat) : String :=
  let base := stem ++ toString i
  if e.debugInfo.isNone || e.proc.decl.nativeLeaf.isSome then base
  else
    let slot := e.slots[i]!.name
    base ++ "_" ++ readableSuffix ((e.proc.decl.sourceSlots.lookup slot).getD slot)

/-- Individual frame fields use the first argumentCount indices. -/
def Emitter.frameName (e : Emitter) := e.slotName "f" e.argumentCount

def Emitter.formal (e : Emitter) (i : Nat) :=
  if e.bound.addresses.contains i then "(*" ++ e.frameName ++ ").f" ++ toString i
  else e.slotName "a" i

def Emitter.labels (e : Emitter) (i : Nat) := e.layout.labels e.slots[i]!.ty

def Emitter.rowName (e : Emitter) (slot : Nat) := e.slotName "row" slot

def Emitter.place (e : Emitter) (i : Nat) : String :=
  let i := (e.sharedInput? i).getD i
  let physical := fun j => if e.staged.val.contains j then e.slotName "place" j
    else if e.supplied.val.contains j then e.slotName "a" j
    else if j < e.argumentCount then "(*" ++ e.formal j ++ ")"
    else if e.borrowedRows.get.contains j then "(*" ++ e.rowName j ++ ")"
    else e.slotName "s" j
  if let some (root,fields) := e.fieldHomes[i]? then
    (e.labels root).descend (physical root) fields
  else physical i

/-- Fitting or caching a stream across stores requires its descriptor to
    stay intact. Bare workers can receive that descriptor by address. -/
def Emitter.separateDescriptors (e : Emitter) (writes views : List Nat) : List String :=
  if writes.isEmpty then [] else
  let homes := views.filterMap fun view =>
    let home := (e.sharedInput? view).getD view
    let addressed := home < e.argumentCount && !e.supplied.val.contains home && !e.staged.val.contains home
    if addressed || e.fieldHomes.contains home then some home else none
  let descriptors := homes.eraseDups.map e.place
  writes.eraseDups.flatMap fun i =>
    let dst := e.place i
    descriptors.map fun src => s!"!vv_byte_ranges_overlap(&{src}, sizeof({src}), {dst}.data, {dst}.len)"

/-- The storage object of a value or a borrowed reference to that value. -/
def Emitter.storagePlace (e : Emitter) (i : Nat) (ty := e.slots[i]!.ty) : String :=
  let place := e.place i
  if isRef ty then "(*" ++ place ++ ")" else place
where
  isRef (t : Ty) := t matches .ref _

def Emitter.contents (e : Emitter) (i : Nat) : Result String := do
  return e.storagePlace i (← e.typeAt i)

def Emitter.bank (_ : Emitter) (i : Nat) : String := s!"banks[{i}]"

def Emitter.bankActuals (e : Emitter) (target : String) (args : List Nat) : List String :=
  if !e.frames.banked target then [] else
    match args with
    | [] => ["NULL"]
    | first :: _ =>
      if args == List.range' first args.length then [if first == 0 then "banks" else s!"(banks + {first})"]
      else ["(struct vive_row *[]){" ++ String.intercalate ", " (args.map e.bank) ++ "}"]

def Emitter.arg (e : Emitter) : Arg → String :=
  C.word fun i => if e.lowWords.contains i then "((uint64_t)" ++ e.place i ++ ")" else e.place i

def Emitter.windowsFit (e : Emitter) (parent : String) (start count pitch rows : Arg) :=
  s!"vv_byte_windows_fit({parent}.len, {e.arg start}, {e.arg count}, {e.arg pitch}, {e.arg rows})"

/-- A valid empty window retains its parent's pointer. For a scaled
    window use the same bounds order as a typed open. -/
def Emitter.byteWindow (e : Emitter) (ty : Ty) (parent : String) (start count : Arg)
    (series : Option (WindowSeries Arg) := none) (nonempty := false) (stride := 1)
    (offsetFirst := stride != 1) : String × String :=
  let first := e.arg start
  let n := e.arg count
  let (outside,off) := match series with
    | none =>
      let (a,b) := if offsetFirst then (first,n) else (n,first)
      (s!"{a} > {parent}.len || {b} > {parent}.len - {a}", first)
    | some grid =>
      let pitch := e.arg grid.pitch
      let rows := e.arg grid.rows
      let index := e.arg grid.index
      (s!"{index} >= {rows} || !{e.windowsFit parent start count grid.pitch grid.rows}",
       s!"({first} + {index} * {pitch})")
  let offset := if stride == 1 then s!"(size_t){off}" else s!"(size_t){off} * {stride}"
  let atByte := s!"{parent}.data + {offset}"
  let data := if nonempty then atByte else s!"({n} ? {atByte} : {parent}.data)"
  (outside,"VV_LITERAL(" ++ e.layout.ctype ty ++ "){ " ++ data ++ ", (size_t)" ++ n ++ " }")

end Vive.Core.Native
