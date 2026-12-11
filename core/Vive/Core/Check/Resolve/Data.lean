-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve.Keys
import Vive.HostView.Resolve
import Vive.Core.Check.Parameters

/-! Resolve host values, product and variant transfers, and synthesized loan operations. -/
namespace Vive.Core.Check

def fieldsFor (p : Program) (d : OperandScope) (record : Nat) (names : List String) : Result (List Nat) := do
  let slot := d.slot record
  if let .array n elem := slot.ty then
    unless names.length == n do throw s!"{slot.ty.spelling} requires {n} elements"
    let fields ← names.mapM (d.typed · elem)
    unique "slot in array transfer" (record :: fields)
    return fields
  let .named name args := slot.ty | throw s!"'{slot.name}' is not a record"
  let r ← findRecord p name
  if r.isHostOwned then throw s!"opaque host type '{name}' cannot be packed or unpacked"
  unless r.canOpenAt d.decl.layoutSite do throw s!"record '{name}' is private to its module"
  unless r.cases.isEmpty do throw s!"use a named case of variant '{name}'"
  unless names.length == r.fields.length do throw s!"'{name}' has {r.fields.length} fields"
  let fields ← names.mapM (d.index)
  unique "slot in record transfer" (record :: fields)
  for (i, f) in fields.zip (r.fieldsAt args) do expectTy (d.slot i) f.ty
  return fields

def resolveProduct (p : Program) (d : OperandScope) (opening : Bool) (name : String) (names : List String) :
    Result Op := do
  let id ← d.index name
  let fields ← fieldsFor p d id names
  return if opening then .unpack id fields else .pack id fields

def resolveVariant (p : Program) (d : OperandScope) (opening : Bool) (name arm : String) (names : List String) :
    Result Op := do
  let target ← d.index name
  let ty := (d.slot target).ty
  let borrowed := opening && (ty matches .ref _)
  let .named n args := if borrowed then ty.referent else ty | throw s!"'{name}' must be a variant"
  let r ← findRecord p n
  unless r.canOpenFrom (some d.decl.origin) || (opening && r.openCases) do throw s!"variant '{n}' is private to its module"
  let some tag := r.cases.findIdx? (·.1 == arm) | throw s!"'{n}' has no case '{arm}'"
  let members := r.caseFields args tag
  unless names.length == members.length do throw s!"case '{arm}' expects {members.length} payloads"
  let fields ← (members.zip names).mapM fun ((f,_),s) => d.typed s (if borrowed then .ref f.ty else f.ty)
  unique "slot in variant transfer" (target :: fields)
  return if opening then .caseOf target tag fields borrowed else .inject target tag fields

def resolveDataOp (p : Program) (d : OperandScope) (words : List String) : Result Op := do
  let i := d.index
  let w := d.word
  let dst := fun n => d.typed n .word
  match words with
  | [op@"lend octets", view, src] | [op@"return octets", view, src] =>
    let root ← i src
    let dst ← i view
    unless (d.slot root).ty.lendsOctets (d.slot dst).ty do throw "incompatible octet loan"
    if op == "lend octets" && (d.slot root).ty.sharesOctets (d.slot dst).ty then
      return .host (.shareBytes dst root)
    return if op == "lend octets" then .lendOctets dst root else .returnOctets dst root ((d.slot dst).ty == .mutbytes)
  | "end loans" :: loans => return .endLoans (← loans.mapM i)
  | [op@"lend elements", view, src] | [op@"return elements", view, src] =>
    let root ← i src
    let dst ← i view
    let ty := (d.slot dst).ty
    if op == "lend elements" && (d.slot root).ty.sharesOctets ty then
      return .host (.shareBytes dst root)
    let some (count,elem) := (d.slot root).ty.elementLoan? ty p.records | throw "incompatible element loan"
    return .object (if op == "lend elements" then .lend dst root count elem
      else .restore root dst count elem ty.isExclusiveView)
  | ["clear", src] => return .clear (← i src)
  | ["dup", out, src] =>
    let source ← i src
    let target ← i out
    let ty := (d.slot target).ty
    let indirect := (d.slot source).ty == .ref ty
    unless indirect do expectTy (d.slot source) ty
    Requirements.Property.duplicate.check p.records ty
    return Op.readPlace target source ty ⟨indirect,[]⟩
  | ["field", out, src, path] => return .host (← HostView.field p d out src path)
  | ["len", out, src] =>
    let (s,_) ← HostView.slice d src
    return .len (← dst out) s
  | ["get", out, src, index] =>
    let (s,elem) ← HostView.slice d src
    return .host (.get (← d.typed out (.host elem.type)) s (← w index))
  | ["str-eq", a, b] => return .host (.textEq (← d.typed a (.host .text)) (← d.typed b (.host .text)))
  | ["bool-eq", a, b] => return .boolEq (← d.typed a .boolean) (← d.typed b .boolean)
  | ["bool-xor", out, a, b] =>
    return .scalar (← d.typed out .boolean) (.boolXor (← d.typed a .boolean) (← d.typed b .boolean))
  | ["bool-word", out, src] => return .scalar (← dst out) (.wordOfBool (← d.typed src .boolean))
  | ["bool-set", out, value] =>
    unless value == "true" || value == "false" do throw "expected bool literal"
    return .scalar (← d.typed out .boolean) (.boolSet (value == "true"))
  | ["parallel dispatch"] => return .joinStart
  | ["move", a, b] =>
    let src ← i a; let target ← i b
    if src == target then throw "a move needs distinct slots"
    if (d.slot src).ty.isBorrowed then throw "borrowed values cannot be moved"
    expectTy (d.slot target) (d.slot src).ty
    return .move src target
  | ["release", name] => return .drop (← d.typed name .owner)
  | ["drop", name] =>
    let src ← i name
    if (d.slot src).ty.isBorrowed && src < d.arguments && (d.slot src).origins.isNone then
      throw "a borrowed parameter cannot be dropped"
    return .drop src
  | "inject" :: name :: arm :: names => resolveVariant p d false name arm names
  | "case" :: name :: arm :: names => resolveVariant p d true name arm names
  | "pack" :: name :: names => resolveProduct p d false name names
  | "unpack" :: name :: names => resolveProduct p d true name names
  | ["u8.from_word", a, b] => return .scalar (← d.typed a .octet) (.octetOfWord (← w b))
  | ["u8.to_word", a, b] => return .scalar (← dst a) (.wordOfOctet (← d.typed b .octet))
  | _ => resolveKeyOp p d words

end Vive.Core.Check
