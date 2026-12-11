-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ExitMasks
import Vive.Core.IR.Display
import Vive.Core.IR.Lanes.Syntax
import Vive.Core.IR.Program

namespace Vive.Core.SSA

def slotName (slots : Array Slot) (i : Nat) : String :=
  match slots[i]? with
  | some slot => slot.name
  | none => toString i

def valueName (slot : Nat → String) : Value → String
  | .input i => "%" ++ slot i
  | .result pc i ok => s!"%{slot i}.{pc}.{if ok then "ok" else "err"}"
  | .param pc i => s!"%{slot i}.{pc}"
  | .literal n => toString n
  | .boolean b => toString b
  | .vacant => "_"

def edgeName : Edge → String
  | .entry => "entry"
  | .from pc e => s!"^{pc}.{match e with | .success => "ok" | .refusal => "err" | .preflight => "preflight"}"

private def binaryText (op : Bin) (a b : String) : String :=
  let binary := fun (name : String) => s!"{name} {a} {b}"
  match op with
  | .add => binary "add" | .sub => binary "sub" | .mul => binary "mul"
  | .band => binary "and" | .bor => binary "or" | .xor => binary "xor"
  | .shl => binary "shl" | .shr => binary "shr" | .mulHi => binary "mulhi"
  | .order => binary "order"
  | .ashr width => s!"sar {a} {b} {width.bits}"
  | .lanes lane width =>
    let args := if lane.unary then a else s!"{a} {b}"
    s!"{lane.spelling} {args} {width.bits}"

private def comparison : Cmp → String
  | .eq => "eq" | .lt => "lt" | .le => "le"

private def bindingText (slot : Nat → String) (role : IR.Role) : Binding → String
  | .place p => "@" ++ slot p.index
  | .value i input yes no =>
    let name := valueName slot
    let incoming := input.elim "_" name
    match role with
    | .address => "&" ++ slot i ++ " (" ++ incoming ++ ")"
    | .read | .take => incoming
    | .clear => slot i
    | .write => yes.elim "_" name
    | .update => incoming ++ " -> " ++ yes.elim "_" name
    | .actual => if yes.isNone && no.isNone then incoming else
      incoming ++ " -> (ok " ++ yes.elim incoming name ++ ", err " ++ no.elim incoming name ++ ")"

private def wordText (slot : Nat → String) : Word → String
  | .literal n => toString n
  | .use v => valueName slot v
  | .load p => "load @" ++ slot p.index

private def operationText (slot : Nat → String) (op : Operation Binding Word) : String := Id.run do
  let word := wordText slot
  if let .set d a := op then return s!"bind {slot d.home} = {word a}"
  match op.mapOperands (bindingText slot) word with
  | .borrow dst src path | .scalar dst (.project src path) =>
    let base := if path.indirect then "(*" ++ src ++ ")" else src
    let place := path.fieldsRev.foldr (fun n parent => s!"{parent}.{n}") base
    let action := if op matches .borrow .. then "borrow" else "read"
    return s!"{dst} = {action} {place}"
  | .bin f d a b => return s!"{d} = {binaryText f a b}"
  | .cmp f a b => return s!"{comparison f} {a} {b}"
  | .len d a => return s!"{d} = len {a}"
  | .byteLoad d a i l => return s!"{d} = bytes.read {a} {i} ({l.bytes} bytes)"
  | .call f _ args windows => return "call " ++ f ++ " (" ++ String.intercalate ", " args ++ ")" ++
      (if windows.isEmpty then "" else " windows " ++ String.intercalate ", " (windows.map fun w =>
        s!"{w.position}[{w.start}, {w.count}]"))
  | o => return o.describe.replace "Vive.Core.Operation." "" |>.replace "\n" " "

/-- A physical frame has no block map. Label each PC so every target
    in the full listing has a corresponding header. -/
private def Graph.displayHead (g : Graph) (pc : Nat) := g.heads[pc]?.getD pc

private def siteLine (g : Graph) (decl : Proc) (slot : Nat → String) (pc : Nat) : String :=
  let site := g.sites[pc]!
  let head := g.displayHead pc
  let name := valueName slot
  let text := match site.instruction with
    | .step op yes no => operationText slot op ++
      (if let some dst := preflight? site.instruction then s!" -> ok ^{yes}, err ^{no}, preflight ^{dst}"
       else if yes == pc+1 && g.heads[yes]? == some head then ""
       else if yes == no && !(op matches .call ..) then s!" -> ^{yes}"
       else s!" -> ok ^{yes}, err ^{no}")
    | .jump dst => s!"jump ^{dst}"
    | .ret ok =>
      -- Named returns already carry the live formals in order. An allocated
      -- frame has only the exit mask and addresses.
      let results := match site.returns with
        | [] => (decl.exitSlots ok).map fun i => "@" ++ slot i
        | uses => uses.map fun (u : Use) => slot u.home ++ " = " ++ name u.value
      "return " ++ (if ok then "ok" else "err") ++ " (" ++ String.intercalate ", " results ++ ")"
    | .fault => "fault"
  s!"  [{pc}] {text}"

/-- Selected instructions omit the enclosing block headers and phi parameters. -/
def Graph.formatSites (g : Graph) (decl : Proc) (pcs : List Nat) : String :=
  String.intercalate "\n" (pcs.map (siteLine g decl (slotName decl.slots.toArray)))

/-- Print the checked SSA before optimization, retaining source PCs so a
    failed proof or emitted branch can be traced to the same instruction. -/
def Graph.format (g : Graph) (decl : Proc) : String := Id.run do
  let slots := decl.slots.toArray
  let slot := slotName slots
  let name := valueName slot
  let mut lines := #[s!"proc {decl.name}"]
  for pc in [:g.sites.size] do
    if g.displayHead pc == pc then
      lines := lines.push s!"^{pc}"
      for p in (g.parametersAt pc).reverse do
        let incoming := p.incoming.map fun (edge,v) => edgeName edge ++ " " ++ name v
        lines := lines.push ("  " ++ name p.value ++ " = phi(" ++ String.intercalate ", " incoming ++ ")")
    lines := lines.push (siteLine g decl slot pc)
  return String.intercalate "\n" lines.toList

end Vive.Core.SSA
