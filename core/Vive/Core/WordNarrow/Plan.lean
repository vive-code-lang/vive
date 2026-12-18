-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Core.LowWord.Rules
import Vive.Core.StoredWord.Scalar
import Vive.Core.WordNarrow.Shift
import Vive.Core.WrittenSlots

/-! Keep a word in the native 32-bit datapath when every write preserves its
    upper zero bits. Loops use the same invariant on every incoming edge. -/
namespace Vive.Core.WordNarrow

abbrev Fits (x : UInt64) := x.toNat < 2^32

/-- Each marked slot can rely on its own incoming bound and the private locals. -/
@[inline] def Selection.supports (s : Selection) (dst src : Nat) :=
  src == dst || s.contains src

namespace Transfer

private def highCount : Arg → Bool
  | .lit k => 32 ≤ k.toNat % 64
  | .reg _ => false

-- This is definitionally `decide (Fits v)` with a machine-word comparison.
@[inline] private def literalFits (v : UInt64) : Bool := v < UInt32.size.toUInt64

@[inline] def arg (narrow : Nat → Bool) : Arg → Bool
  | .lit v => literalFits v
  | .reg i => narrow i

@[inline] def bin (narrow : Nat → Bool) (op : Bin) (a b : Arg) : Bool := match op with
  | .shr => arg narrow a || highCount b
  | .order => true
  | _ => LowWord.bitwise32 (arg narrow) op a b

abbrev Callees := String → Option Selection
def unknown : Callees := fun _ => none

/-- A repeated actual may widen if any of its positions lacks a guarantee. -/
def losses (args : List Nat) (safe : Selection) :=
  Analysis.Indexed.filterMap args fun j i => if safe.marked j then none else some i

/-- Writes that may change a width, including both returns of an ordinary call. -/
def writes (f : Callees) (op : Op) : Option (List Nat) :=
  match op with
  | .call name _ args [] =>
    some <| match f name with
      | some safe => if safe.first == args.length then losses args safe else args
      | none => args
  | _ => Range.writtenSlots true op

def keepsBound (s : Selection) (i : Nat) (op : Op) : Bool :=
  let narrow := s.supports i
  match op with
  | .countZeros .. | .clear _ | .scalar _ (.bits .binary32 _) => true
  | .set _ a => arg narrow a
  | .bin f _ a b => bin narrow f a b
  | .select _ _ _ _ a b => arg narrow a && arg narrow b
  | .lookup _ t => t.words.all literalFits
  | .byteLoad _ _ _ layout => decide (layout.bytes ≤ 4)
  | _ => false

end Transfer

open Transfer

def valid (callee : Callees) (s : Selection) : Instr → Bool
  | .step op .. => (writes callee op).any fun dsts =>
    dsts.all fun i => !s.marked i || keepsBound s i op
  | _ => true

/-- A mark certifies the arity and every write that can affect its bound. -/
structure Plan (callee : Callees) (proc : CheckedProc) where
  selected : Selection
  checked : ∀ {i}, selected.marked i → selected.first = proc.decl.args.length ∧ proc.code.all (valid callee selected)

theorem Plan.localSlot (c : Plan f q) (used : c.selected.contains i) : q.decl.args.length ≤ i := by
  rw [← (c.checked (Bool.and_eq_true_iff.mp used).2).1]
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp used).1

private def empty (callee : Callees) (proc : CheckedProc) : Plan callee proc :=
  ⟨{},by simp [Selection.marked]⟩

private abbrev Users := Array (List (Nat × Op))

private def remember (s : Selection) (d : Nat) (op : Op) (users : Users) :=
  let add (users : Users) (src : Arg) := match src with
    | .reg i => if d != i && s.contains i then users.modify i ((d,op) :: ·) else users
    | _ => users
  match op with
  | .set _ a => add users a
  | .bin _ _ a b | .select _ _ _ _ a b => add (add users a) b
  | _ => users

private structure Work extends Selection where
  users : Users
  lost : List Nat := []

private def Work.visit (s : Work) (d : Nat) (op : Op) (firstPass := true) : Work :=
  if !s.toSelection.marked d then s
  else if !keepsBound s.toSelection d op then {s with mask := s.mask.set! d false, lost := d :: s.lost}
  else if firstPass then {s with users := remember s.toSelection d op s.users}
  else s

/-- Each slot loses its bound at most once. Revisit earlier writes that depended on it. -/
private def Work.close (s : Work) : Array Bool :=
  match s.lost with
  | [] => s.mask
  | i :: rest =>
    close (s.users[i]!.foldl (fun w (d,op) => w.visit d op (firstPass := false)) {s with lost := rest})
partial_fixpoint

private def solve (callee : Callees) (proc : CheckedProc) (formals : Bool) : Option (Plan callee proc) := do
  let first := proc.decl.args.length
  let mut mask := Array.replicate first formals
  for s in proc.decl.locals do mask := mask.push (s.ty == .word)
  let mut work : Work := {first,mask, users := Array.replicate mask.size []}
  for ins in proc.code do
    if let .step op .. := ins then
      let dsts ← writes callee op
      work := dsts.foldl (fun st d => st.visit d op) work
  let s : Selection := ⟨first,work.close⟩
  guard (formals || s.mask.contains true)
  if ok : proc.code.all (valid callee s) then some ⟨s,fun _ => ⟨rfl,ok⟩⟩ else none

private def analyze (callee : Callees) (proc : CheckedProc) :=
  (solve callee proc false).getD (empty callee proc)

private def arguments (callee : Callees) (proc : CheckedProc) : Option (Plan callee proc) := do
  guard (proc.decl.nativeLeaf.isNone && !proc.code.isEmpty)
  solve callee proc true

private abbrev Row := Thunk (Option Selection)
private abbrev Table := Std.HashMap String Row

abbrev Summaries := Thunk Table

private def Table.lookup (table : Table) : Callees :=
  fun name => table[name]?.bind (·.get)

private def summary (calls : Callees) (q : CheckedProc) :=
  (arguments calls q).map Plan.selected

-- Abstracting the membership proof keeps the old table out of the lookup closure.
private abbrev Dependencies (member : String → Row → Prop) :=
  Std.DHashMap String fun name => {row // member name row}

private def dependencies (table : Table) (calls : List (String × List Ty)) :
    Dependencies (fun name row => table[name]? = some row) :=
  calls.foldl (fun kept (name,_) => match (table[name]?).attach with
    | some row => kept.insert name row
    | none => kept) {}

private def Dependencies.lookup (rows : Dependencies member) : Callees :=
  fun name => (rows.get? name).bind (·.val.get)

private def addSummary (defs : Std.HashMap String CheckedProc) (q : CheckedProc) (later : Table) :=
  let name := q.decl.name
  let deps := dependencies later (q.graph.flow.get.toOption.map (·.calls) |>.getD [])
  later.insert name (Thunk.mk fun _ => defs[name]?.bind (summary deps.lookup))

/-- Each worker is analyzed on demand. Its thunk retains only the already
    indexed callees from its own call list. Back edges carry no bounds.
    The declaration index preserves first-match lookup. -/
def summaries (p : Checked) (defs := Thunk.mk fun _ => p.proceduresByName) : Summaries :=
  Thunk.mk fun _ => p.procs.foldr (addSummary defs.get) {}

def Summaries.lookup (index : Summaries) : Callees := index.get.lookup

/-- The guarantee holds for each resolved procedure that has a summary. -/
def Sound (p : Checked) (guarantee : CheckedProc → Selection → Prop) (f : Callees) :=
  ∀ {name q safe}, p.procs.find? (·.decl.name == name) = some q → f name = some safe → guarantee q safe

/-- Lift a guarantee from one checked summary to the whole call index. -/
theorem summaries_sound (p : Checked)
    (step : ∀ {f q}, Sound p guarantee f → (plan : Plan f q) → guarantee q plan.selected) :
    Sound p guarantee (summaries p).lookup := by
  change Sound p guarantee (p.procs.foldr (addSummary p.proceduresByName) {}).lookup
  generalize p.procs = qs
  induction qs with
  | nil => simp [Sound,Table.lookup]
  | cons q qs ih =>
    intro name proc safe found got
    simp only [List.foldr_cons,addSummary,Table.lookup,Std.HashMap.getElem?_insert] at got
    by_cases same : q.decl.name = name
    · simp [same,Thunk.get,Checked.proceduresByName_eq,found] at got
      obtain ⟨cert,_,rfl⟩ := Option.map_eq_some'.mp got
      refine step ?_ cert
      intro n q s declared resolved
      obtain ⟨row,_,ran⟩ := Option.bind_eq_some.mp resolved
      exact ih declared (by simpa [Table.lookup,row.property] using ran)
    · apply ih found
      simpa [Table.lookup,same] using got

/-- Unsigned extrema and bitwise operations that update one of their operands. -/
def accumulator? : Instr → Option Nat
  | .step (.bin op d (.reg i) (.reg j)) .. =>
    if (op matches .band | .bor | .xor) && (i == d || j == d) then some d else none
  | .step (.select cmp d x y a b) .. =>
    if (x == .reg d || y == .reg d) &&
        (StoredWord.selectsMin cmp x y a b || StoredWord.selectsMin cmp x y b a) then some d else none
  | _ => none

def plan (f : Callees) (proc : CheckedProc) : Plan f proc :=
  if proc.code.any (fun
    | .step (.bin .shr _ (.reg _) (.lit _)) .. => true
    | .step (.bin .bor ..) .. | .step (.bin .xor ..) .. => true
    | ins => (accumulator? ins).isSome) then analyze f proc else empty f proc

def selectWith (index : Summaries) (proc : CheckedProc) := (plan index.lookup proc).selected

def select (p : Checked) (proc : CheckedProc) := selectWith (summaries p) proc

theorem selected_local (hit : i ∈ select graph proc) : proc.decl.args.length ≤ i :=
  (plan (summaries graph).lookup proc).localSlot (Selection.contains_iff_mem.mpr hit)

/-- A closed set of locals whose word values fit the 32-bit datapath.
    This analysis uses the procedure alone, so external replies can
    supply arbitrary values to their listed arguments. -/
abbrev Locals (proc : CheckedProc) := Plan unknown proc

def locals (proc : CheckedProc) : Locals proc := analyze unknown proc

def Locals.upper? (c : Locals proc) : Arg → Option Nat
  | .lit n => some n.toNat
  | .reg i => if c.selected.contains i then some (2^32-1) else none

end Vive.Core.WordNarrow
