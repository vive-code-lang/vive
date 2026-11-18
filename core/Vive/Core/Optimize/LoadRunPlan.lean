import Vive.Core.IR.Program

/-! One length test can cover a sequence of literal-index word loads. The normal
    instructions remain available to a short input or a jump into the middle. -/
namespace Vive.Core.LoadRuns

structure Read where
  dst : Nat
  index : UInt64
  deriving Inhabited

/-- Every successful edge in a group is an instruction in the original procedure.
    No read overwrites the descriptor that supplied the common bound. -/
inductive Chain (proc : CheckedProc) (source failure : Nat) : Nat → List Read → Nat → Prop where
  | stop : Chain proc source failure pc [] pc
  | read (hit : proc.code[pc]? = some (.step (.load dst source (.lit index)) yes failure))
      (away : dst ≠ source) (rest : Chain proc source failure yes reads finish) :
      Chain proc source failure pc (⟨dst, index⟩ :: reads) finish

structure Group (proc : CheckedProc) (source failure start : Nat) where
  reads : List Read
  finish : Nat
  checked : Chain proc source failure start reads finish

private def collect (proc : CheckedProc) (source pc failure : Nat) : Nat → Group proc source failure pc
  | 0 => ⟨[], pc, .stop⟩
  | fuel + 1 => Id.run do
    match hit : proc.code[pc]? with
    | some (.step (.load dst s (.lit idx)) yes no) =>
      if h : s = source ∧ dst ≠ source ∧ yes = pc + 1 ∧ no = failure then
        let rest := collect proc source yes failure fuel
        return ⟨⟨dst,idx⟩ :: rest.reads, rest.finish,
          .read (h.2.2.2 ▸ h.1 ▸ hit) h.2.1 rest.checked⟩
      return ⟨[],pc,.stop⟩
    | _ => return ⟨[],pc,.stop⟩

def maximum : List Read → Nat
  | [] => 0
  | r :: rest => max r.index.toNat (maximum rest)

/-- Each read replaces the same word with the next element of the view. -/
def consecutive (dst first : Nat) : List Read → Bool
  | [] => true
  | r :: rs => r.dst == dst && r.index.toNat == first && consecutive dst (first+1) rs

/-- Emit at most sixteen copied assignments. Consecutive overwrites collapse to
    one assignment, so up to sixty-four may share a single comparison. Distinct
    recovery edges keep their ordinary checks. -/
def atPC? (proc : CheckedProc) (source pc failure : Nat) : Option (Group proc source failure pc) := do
  let group := collect proc source pc failure 16
  guard (group.reads.length ≥ 3)
  if group.reads.length == 16 then
    if let head :: _ := group.reads then
      if consecutive head.dst head.index.toNat group.reads then
        let longer := collect proc source pc failure 64
        if consecutive head.dst head.index.toNat longer.reads then return longer
  return group

structure EntryMinimum (proc : CheckedProc) where
  source : Nat
  failure : Nat
  group : Group proc source failure 0
  nonempty : group.reads ≠ []
  refused : proc.code[failure]? = some (.ret false)
  spanInput : (proc.decl.args[source]?).any (fun arg => arg.live && arg.ty == .span) = true

def entryMinimum? (proc : CheckedProc) : Option (EntryMinimum proc) := do
  match (proc.code[0]? : Option Instr) with
  | some (.step (.load _ src (.lit _)) _ no) =>
    if span : (proc.decl.args[src]?).any (fun arg => arg.live && arg.ty == .span) = true then
      match ret : proc.code[no]? with
      | some (.ret false) =>
        let g ← atPC? proc src 0 no
        match present : g.reads with
        | [] => none
        | _ :: _ => return ⟨src,no,g,(by simp [present]),ret,span⟩
      | _ => none
    else none
  | _ => none

end Vive.Core.LoadRuns
