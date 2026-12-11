import Vive.Core.IR.Program

/-! A sequence of field reads and comparisons can share an entry length check
    when its only early exit is an ordinary refusal and it changes only locals. -/
namespace Vive.Core.BytePrefix

def testOp (op : Cmp) (dst : Nat) (word : UInt64) (left : Bool) : Op :=
  if left then .cmp op (.lit word) (.reg dst) else .cmp op (.reg dst) (.lit word)

inductive Chain (proc : CheckedProc) (source failure : Nat) :
    Nat → Option Nat → Nat → Nat → Prop where
  | stop : Chain proc source failure pc last 0 0
  | read (hit : proc.code[pc]? = some (.step (.byteLoad dst source (.lit i) layout) yes failure))
      (localWord : proc.decl.args.length ≤ dst) (slot : dst < proc.decl.slots.length)
      (away : dst ≠ source) (rest : Chain proc source failure yes (some dst) need count) :
      Chain proc source failure pc last (max (i.toNat + layout.bytes) need) (count+1)
  | test (hit : proc.code[pc]? = some (.step (testOp op dst w left) yes failure))
      (rest : Chain proc source failure yes (some dst) need count) :
      Chain proc source failure pc (some dst) need (count+1)

structure Prefix (proc : CheckedProc) (source failure pc : Nat) (last : Option Nat) where
  need : Nat
  count : Nat
  checked : Chain proc source failure pc last need count

private def collect (proc : CheckedProc) (source failure pc : Nat) (last : Option Nat) :
    Nat → Prefix proc source failure pc last
  | 0 => ⟨0,0,.stop⟩
  | fuel+1 => Id.run do
    match hit : proc.code[pc]? with
    | some (.step (.byteLoad dst s (.lit i) layout) yes no) =>
      if h : s = source ∧ no = failure ∧ yes = pc+1 ∧ proc.decl.args.length ≤ dst ∧
          dst < proc.decl.slots.length ∧ dst ≠ source then
        let rest := collect proc source failure yes (some dst) fuel
        return ⟨max (i.toNat+layout.bytes) rest.need, rest.count+1,
          .read (h.2.1 ▸ h.1 ▸ hit) h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 rest.checked⟩
      return ⟨0,0,.stop⟩
    | some (.step (.cmp _ (.reg dst) (.lit _)) yes no) =>
      if h : last = some dst ∧ no = failure ∧ yes = pc+1 then
        let rest := collect proc source failure yes (some dst) fuel
        return ⟨rest.need,rest.count+1,h.1.symm ▸ .test (left := false) (h.2.1 ▸ hit) rest.checked⟩
      return ⟨0,0,.stop⟩
    | some (.step (.cmp _ (.lit _) (.reg dst)) yes no) =>
      if h : last = some dst ∧ no = failure ∧ yes = pc+1 then
        let rest := collect proc source failure yes (some dst) fuel
        return ⟨rest.need,rest.count+1,h.1.symm ▸ .test (left := true) (h.2.1 ▸ hit) rest.checked⟩
      return ⟨0,0,.stop⟩
    | _ => return ⟨0,0,.stop⟩

structure Entry (proc : CheckedProc) where
  source : Nat
  failure : Nat
  fields : Prefix proc source failure 0 none
  refused : proc.code[failure]? = some (.ret false)

def entry? (proc : CheckedProc) : Option (Entry proc) := do
  let some (.step (.byteLoad _ src (.lit i) layout) _ no) := (proc.code[0]? : Option Instr) | none
  let arg ← proc.decl.args[src]?
  guard (arg.live && (arg.ty == .bytes || arg.ty == .mutbytes))
  match ret : proc.code[no]? with
  | some (.ret false) =>
    let fields := collect proc src no 0 none 24
    guard (i.toNat + layout.bytes < fields.need)
    return ⟨src,no,fields,ret⟩
  | _ => none

end Vive.Core.BytePrefix
