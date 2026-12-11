-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Analysis.Membership
import Vive.C.Statement.Render
import Vive.Core.CLayout.Types
import Vive.Core.Native.CallOperands
import Vive.Core.Native.WorkerPrototype

namespace Vive.Core.Native

private structure SelectedLink where
  selector : Nat
  value : UInt64
  next : Nat
  args : List Nat
  symbol : String

@[noinline] private def linkTest? : Instr → Option (Nat × UInt64 × Nat × Nat)
  | .step (.cmp .eq (.reg slot) (.lit value)) yes no => some (slot, value, yes, no)
  | _ => none

@[noinline] private def linkCall? : Instr → Option (String × List Nat × Nat × Nat)
  | .step (.call name [] args []) yes no => some (name, args, yes, no)
  | _ => none

private def terminal? : Instr → Option Bool
  | .ret ok => some ok
  | _ => none

/-- A table entry can forward a supplied value of the exact formal type.
    A read-only reborrow changes the type and needs its own descriptor. -/
private def Emitter.forwardsValues (e : Emitter) (callee : CheckedProc) (args : List Nat) : Bool :=
  let values := e.inputs[callee.decl.name]?.getD []
  Analysis.withMembers values.length values fun byValue =>
    Analysis.Indexed.all (args.zip callee.decl.args) fun pos (i,formal) =>
      byValue pos && e.supplied.val.contains i && (e.typeAt i).toOption.any (· == formal.ty)

@[noinline] private def Emitter.selectedLink? (e : Emitter) (direct : String → Bool)
    (pc : Nat) : Option SelectedLink := do
  let code := e.proc.code
  let (key, value, branch, next) ← code[pc]?.bind linkTest?
  let (name, args, ok, refused) ← code[branch]?.bind linkCall?
  guard (next > pc && !direct name && e.ordinaryCall branch)
  guard ((code[ok]?.bind terminal?) == some true && (code[refused]?.bind terminal?) == some false)
  let q ← e.graph.findProc? name
  let .linked w ← q.decl.nativeLeaf | none
  guard (!w.banks && !w.mayFault && !q.decl.capabilities.used && e.forwardsValues q args)
  return ⟨key, value, next, args, (workerLink w.toLinkedWorker e.fpEnvironment).symbol⟩

/-- A dense choice among linked, argument-forwarding calls can select the
    callee first and pass its addressable arguments once. -/
private def Emitter.emitChoice? (e : Emitter) (prototype : String)
    (direct : String → Bool) : Option String := do
  let first ← e.selectedLink? direct 0
  guard (!e.banked && !e.proc.decl.capabilities.used && e.layout.imports?.isNone && !e.faulty.contains e.proc.decl.name)
  guard (e.bound.parameters.isEmpty && e.bound.forwarding?.isNone && e.bound.atCall.isEmpty)
  guard (!e.frames.privateBanks.contains e.proc.decl.name && e.supplied.val.contains first.selector)
  guard ((Std.HashSet.ofList first.args).size == first.args.length)
  guard (e.proc.decl.args.all fun s => s.ty.isScalar || s.ty.isByteView || (s.ty matches .ref _))
  let params := workerParams first.args.length
  let mut entries : Std.HashMap Nat String := {}
  let mut decls := #["struct vive_row;"]
  let mut lo := first.value.toNat
  let mut hi := lo
  let mut pc := 0
  for _ in [:e.proc.code.size] do
    if let some status := e.proc.code[pc]?.bind terminal? then
      let count := hi - lo + 1
      -- Spend at most one key and one pointer per occupied slot.
      guard (entries.size >= 2 && count <= entries.size * 2)
      let symbols := (List.range count).map fun i => entries.getD (lo+i) "NULL"
      let index := e.place first.selector ++ s!" - UINT64_C({lo})"
      let holes := if count == entries.size then "" else " || !entries[index]"
      let args := "NULL" :: first.args.map (fun i => "(void *)&" ++ e.place i)
      return String.intercalate "\n" decls.toList ++ "\n" ++ C.function prototype [
        .text s!"  typedef int (*Entry)({params});",
        .text ("  static const Entry entries[] = {" ++ String.intercalate ", " symbols ++ "};"),
        .text s!"  const uint64_t index = {index};",
        .text s!"  if (index >= {count}{holes}) return {status};",
        .text ("  return entries[index](" ++ String.intercalate ", " args ++ ");")]
    let arm ← if pc == 0 then some first else e.selectedLink? direct pc
    let n := arm.value.toNat
    guard (arm.selector == first.selector && arm.args == first.args && !entries.contains n)
    entries := entries.insert n arm.symbol
    decls := decls.push s!"extern int {arm.symbol}({params});"
    lo := min lo n
    hi := max hi n
    pc := arm.next
  none

def Emitter.linkedChoice? (e : Emitter) (prototype : String)
    (direct : String → Bool) : Option String :=
  if e.debugInfo.isSome || !e.proc.decl.locals.isEmpty then none else e.emitChoice? prototype direct

end Vive.Core.Native
