import Vive.Core.RangeFacts
import Vive.Core.Optimize.BytePredicates

namespace Vive.Core.Range

private def access : Instr → Option (Nat × Nat)
  | .step (.load _ owner (.reg i)) .. | .step (.store owner (.reg i) _) ..
  | .step (.byteLoad _ owner (.reg i) .u8) .. | .step (.byteStore owner (.reg i) _ .u8) .. => some (owner,i)
  | _ => none

private def test : Instr → Option (Nat × Nat)
  | .step (.cmp .lt (.reg i) (.reg n)) .. | .step (.cmp .le (.reg n) (.reg i)) .. => some (i,n)
  | _ => none

private def certify (proc : CheckedProc) (rule : Rule) (gate : Bool) (uses : List Nat) :
    Option (Certificate proc gate) := do
  guard !uses.isEmpty
  match closed : rule.solve proc gate with
  | none => none
  | some table =>
    let c : Certificate proc gate := ⟨rule,table,closed⟩
    guard <| uses.any fun pc => c.admits pc rule.storage (.reg rule.index)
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

private def onBackedge (code : Array Instr) (pc : Nat) :=
  code.any (start := pc) fun
    | .jump dst => dst ≤ pc
    | .step _ yes no => yes ≤ pc || no ≤ pc
    | _ => false

private def accessSites (code : Array Instr) : List ((Nat × Nat) × Nat) := Id.run do
  let mut sites := []
  for h : pc in [:code.size] do
    if let some pair := access code[pc] then sites := (pair,pc) :: sites
  return sites.reverse

/-- A repeated-byte run clips its own extent before checking any bytes.
    An entry bound would emit a second copy of the same scan. -/
private def repeatedReads (proc : CheckedProc) : Array Nat := Id.run do
  let loops := Thunk.mk fun _ => Loops.discover proc
  let mut covered := #[]
  for pc in [:proc.code.size] do
    let some src := ByteScan.Source.read? proc pc | continue
    let some scan := BytePredicates.plan? proc src | continue
    if (scan.byteRun? (loops.get.atHeader? pc)).isSome then covered := covered.push src.load
  return covered

/-- Match actual memory uses with comparisons of the same cursor. The forward
    solver independently checks both edges at every PC, including backedges.
    An entry guard is useful only when it removes a check the ungated proof kept. -/
def select (proc : CheckedProc) : Plan proc := Id.run do
  if proc.code.size > 96 || proc.decl.slots.length > 32 then return {}
  let sites := accessSites proc.code
  if sites.isEmpty then return {}
  let code := proc.code.toList
  let accesses := (sites.map Prod.fst).eraseDups
  let tests := (code.filterMap test).eraseDups
  let rules := (accesses.flatMap fun (s,i) =>
    tests.filterMap fun (j,n) => if i == j && s != i && s != n then some (Rule.mk s i n) else none).take 8
  if rules.isEmpty then return {}
  let lengths := code.filterMap fun
    | .step (.len limit storage) .. => some (storage,limit)
    | _ => none
  let gates := ((rules.filter (usableGate proc.decl)).map fun r => (r.storage,r.limit)).eraseDups
  let multi := gates.length > 1
  let byteView := fun i => (proc.decl.args[i]?).any (·.ty.isByteView)
  let clipped := Thunk.mk fun _ => repeatedReads proc
  let mut p : Plan proc := {}
  for r in rules do
    let uses := sites.filterMap fun (pair,pc) => if pair == (r.storage,r.index) then some pc else none
    -- With neither an entry guard nor a length read for this pair, cap stays false.
    if lengths.contains (r.storage,r.limit) then
      if let some known := certify proc r false uses then p := { p with known := known :: p.known }
    if (multi || byteView r.storage) && usableGate proc.decl r then
      let pending := uses.filter fun pc =>
        !p.admits false pc r.storage (.reg r.index) && onBackedge proc.code pc && !clipped.get.contains pc
      if let some gated := certify proc r true pending then p := { p with guarded := gated :: p.guarded }
  return if p.guards.length > 1 || p.guards.any (fun g => byteView g.1) then p else { p with guarded := [] }

end Vive.Core.Range
