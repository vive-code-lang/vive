import Vive.Values.RangeFacts

namespace Vive.Values.Range

private def access : Instr → Option (Nat × Nat)
  | .step (.load _ owner (.reg i)) .. | .step (.store owner (.reg i) _) ..
  | .step (.byteLoad _ owner (.reg i) .u8) .. | .step (.byteStore owner (.reg i) _ .u8) .. => some (owner,i)
  | _ => none

private def test : Instr → Option (Nat × Nat)
  | .step (.cmp .lt (.reg i) (.reg n)) .. | .step (.cmp .le (.reg n) (.reg i)) .. => some (i,n)
  | _ => none

private def certify (proc : CheckedProc) (rule : Rule) (gate : Bool) : Option (Certificate proc gate) := do
  match closed : rule.solve proc gate with
  | none => none
  | some table =>
    let c : Certificate proc gate := ⟨rule,table,closed⟩
    guard <| proc.code.toList.zipIdx.any fun (ins,pc) =>
      (access ins).any fun (s,i) => c.admits pc s (.reg i)
    return c

structure Plan (proc : CheckedProc) where
  known : List (Certificate proc false) := []
  guarded : List (Certificate proc true) := []

private def guardList (cs : List (Certificate proc true)) : List (Nat × Nat) :=
  cs.foldr (fun c gs => gs.insert (c.rule.storage,c.rule.limit)) []

def Plan.guards (p : Plan proc) := guardList p.guarded

/-- A common endpoint often stops at the first short column. Keeping its
    checked loop in the original function lets the C compiler use caller facts. -/
def outlinesFallback : List (Nat × Nat) → Bool
  | [] => false
  | (_,first) :: rest => rest.any fun (_,stop) => stop != first

theorem Plan.contains_guard (p : Plan proc) (h : c ∈ p.guarded) : (c.rule.storage,c.rule.limit) ∈ p.guards := by
  suffices ∀ (cs : List (Certificate proc true)), c ∈ cs → (c.rule.storage,c.rule.limit) ∈ guardList cs from this _ h
  intro cs
  induction cs with
  | nil => simp
  | cons first rest ih =>
    intro member
    change _ ∈ (guardList rest).insert _
    rcases List.mem_cons.mp member with rfl | prior
    · exact List.mem_insert_self
    · exact List.mem_insert_of_mem (ih prior)


def Plan.admits (p : Plan proc) (hot : Bool) (pc owner : Nat) (idx : Arg) :=
  p.known.any (·.admits pc owner idx) || (hot && p.guarded.any (·.admits pc owner idx))

private def usableGate (d : Proc) (r : Rule) :=
  (d.args[r.storage]?).any (fun s => s.live && (s.ty == .owner || s.ty == .span || s.ty.isByteView)) &&
  (d.args[r.limit]?).any (fun s => s.live && s.ty == .word)

private def onBackedge (code : List Instr) (pc : Nat) :=
  code.zipIdx.any fun (ins,fromPc) => pc ≤ fromPc && match ins with
    | .jump toPc => toPc ≤ pc
    | .step _ yes no => yes ≤ pc || no ≤ pc
    | _ => false

/-- Match actual memory uses with comparisons of the same cursor. The forward
    solver independently checks both edges at every PC, including backedges.
    An entry guard is useful only when it removes a check the ungated proof kept. -/
def select (proc : CheckedProc) : Plan proc := Id.run do
  if proc.code.size > 96 || proc.decl.slots.length > 32 then return {}
  let code := proc.code.toList
  let accesses := (code.filterMap access).eraseDups
  if accesses.isEmpty then return {}
  let tests := (code.filterMap test).eraseDups
  let rules := (accesses.flatMap fun (s,i) =>
    tests.filterMap fun (j,n) => if i == j && s != i && s != n then some (Rule.mk s i n) else none).take 8
  let gates := ((rules.filter (usableGate proc.decl)).map fun r => (r.storage,r.limit)).eraseDups
  let multi := gates.length > 1
  let byteView := fun i => (proc.decl.args[i]?).any (·.ty.isByteView)
  let mut p : Plan proc := {}
  for r in rules do
    if let some known := certify proc r false then p := { p with known := known :: p.known }
    if (multi || byteView r.storage) && usableGate proc.decl r then
      if let some gated := certify proc r true then
        let extra := code.zipIdx.any fun (ins,pc) => (access ins).any fun (s,i) =>
          gated.admits pc s (.reg i) && !p.admits false pc s (.reg i) && onBackedge code pc
        if extra then p := { p with guarded := gated :: p.guarded }
  return if p.guards.length > 1 || p.guards.any (fun g => byteView g.1) then p else { p with guarded := [] }

end Vive.Values.Range
