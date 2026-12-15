-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.LowWord.Rules
import Vive.Core.StoredWord.Scalar
import Vive.Core.WordNarrow.Shift
import Vive.Core.WrittenSlots

/-! Keep a word in the native 32-bit datapath when every write preserves its
    upper zero bits. Loops use the same invariant on every incoming edge. -/
namespace Vive.Core.WordNarrow

abbrev Fits (x : UInt64) := x.toNat < 2^32

namespace Transfer

private def highCount : Arg → Bool
  | .lit k => 32 ≤ k.toNat % 64
  | .reg _ => false

def arg (narrow : Nat → Bool) : Arg → Bool
  | .lit v => decide (Fits v)
  | .reg i => narrow i

def bin (narrow : Nat → Bool) (op : Bin) (a b : Arg) : Bool := match op with
  | .shr => arg narrow a || highCount b
  | .order => true
  | _ => LowWord.bitwise32 (arg narrow) op a b

def smallScalar : ScalarInstr → Bool
  | .bits .binary32 _ => true
  | _ => false

abbrev Callees := String → Option (Array Bool)
def unknown : Callees := fun _ => none

/-- Only the analysis sees the reduced set of writes. A repeated actual
    remains in the list if any of its positions lacks a guarantee. -/
def losses (args : List Nat) (safe : Array Bool) :=
  args.zipIdx.filterMap fun (i,j) => if safe[j]?.getD false then none else some i

def writes (f : Callees) (op : Op) : Op :=
  match op with
  | .call name types args [] =>
    match f name with
    | some safe => if safe.size == args.length then .call name types (losses args safe) [] else op
    | none => op
  | _ => op

def keeps (narrow : Nat → Bool) (i : Nat) (op : Op) : Bool :=
  match op with
  | .countZeros .. | .clear _ => true
  | .scalar d op => i != d || smallScalar op
  | .set d a => i != d || arg narrow a
  | .bin f d a b => i != d || bin narrow f a b
  | .select _ d _ _ a b => i != d || (arg narrow a && arg narrow b)
  | .lookup d t => i != d || t.words.all (fun w => decide (Fits w))
  | .byteLoad d _ _ layout => i != d || decide (layout.bytes ≤ 4)
  | .byteStore .. => true
  | .call _ _ actual _ => !actual.contains i
  | _ => Range.preservesSlot i op

def allowed (proc : CheckedProc) (narrow : List Nat) (callee : Callees) (i : Nat) :=
  proc.code.all fun
    | .step op .. => keeps narrow.contains i (writes callee op)
    | _ => true

end Transfer

open Transfer

/-- At indexed writes a call already lists this slot among its losses. -/
private def keepsWrite (slots : Nat → Bool) (i : Nat) (op : Op) :=
  match op with
  | .call .. => false
  | _ => keeps slots i op

@[inline] private def live (mask : Array Bool) (slot : Nat) := mask[slot]?.getD false

structure Plan (callee : Callees) (proc : CheckedProc) where
  selected : Selection
  localSlot : ∀ i ∈ selected.toList, proc.decl.args.length ≤ i
  closed : ∀ i ∈ selected.toList, allowed proc selected.toList callee i = true

def Plan.slots (p : Plan callee proc) := p.selected.toList

private def empty (callee : Callees) (proc : CheckedProc) : Plan callee proc :=
  ⟨{},by simp [Selection.toList],by simp [Selection.toList]⟩

private theorem not_written (known : Range.writtenSlots true op = some dsts) (away : i ∉ dsts) :
    keeps narrow i op = true := by
  have preserved : Range.preservesSlot i op = true := by
    simp [Range.preservesSlot,known,away]
  have single {d : Nat} (h : (![d].contains i) = true) : (i != d) = true := by
    simpa [List.contains_iff_mem] using h
  unfold keeps
  split <;> first
    | rfl
    | exact preserved
    | exact Bool.or_eq_true_iff.mpr (.inl preserved)
    | exact Bool.or_eq_true_iff.mpr (.inl (single preserved))

private def inputs : Op → List Nat
  | .set _ a => regs [a]
  | .bin _ _ a b | .select _ _ _ _ a b => regs [a,b]
  | _ => []
where
  regs (args : List Arg) := args.filterMap fun | .reg i => some i | .lit _ => none

private structure Uses where
  definitions : Array (List Op)
  users : Array (List (Nat × Op))
  edges : Nat := 0

private def index (proc : CheckedProc) (callee : Callees) : Option Uses := do
  let n := proc.decl.slots.length
  let mut uses := { definitions := Array.replicate n [], users := Array.replicate n [] : Uses }
  for ins in proc.code do
    if let .step op .. := ins then
      let op := writes callee op
      let dsts ← Range.writtenSlots true op
      for d in dsts do
        uses := { uses with definitions := uses.definitions.modify d (op :: ·) }
        for src in inputs op do
          uses := { uses with users := uses.users.modify src ((d,op) :: ·), edges := uses.edges + 1 }
  return uses

/-- Each slot loses its bound at most once. Revisit only the writes that
    read it, even when many unrelated writes share their destination. -/
private def removeWide (g : Uses) : Nat → List Nat → Array Bool → Array Bool
  | _, [], mask => mask
  | 0, _ :: _, _ => #[]
  | fuel+1, i :: todo, mask =>
    if !live mask i then removeWide g fuel todo mask else
      let mask := mask.set! i false
      let next := (g.users[i]?.getD []).foldl (fun pending (dst,op) =>
        if live mask dst && !keepsWrite (live mask) dst op then dst :: pending else pending) todo
      removeWide g fuel next mask

private def validates (slots : Nat → Nat → Bool) (marked : Nat → Bool) (op : Op) :=
  (Range.writtenSlots true op).any fun dsts => dsts.all fun i => !marked i || keeps (slots i) i op

private theorem validated (valid : validates slots marked op = true) (mark : marked i = true) :
    keeps (slots i) i op = true := by
  cases known : Range.writtenSlots true op with
  | none => simp [validates,known] at valid
  | some dsts =>
    by_cases mem : i ∈ dsts
    · have all : dsts.all (fun j => !marked j || keeps (slots j) j op) = true := by
        simpa [validates,known] using valid
      simpa [List.contains_iff_mem,mark] using List.all_eq_true.mp all i mem
    · exact not_written known mem

private def verify (callee : Callees) (proc : CheckedProc) (mask : Array Bool) : Plan callee proc :=
  let selected : Selection := ⟨proc.decl.args.length, mask⟩
  let mark := selected.contains
  if proof : proc.code.all (fun | .step op .. => validates (fun _ => mark) mark (writes callee op) | _ => true) then
    ⟨selected,by
      intro i mem
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).1,by
      intro i mem
      apply Array.all_eq_true.mpr
      intro pc bound
      have valid := Array.all_eq_true.mp proof pc bound
      cases ins : proc.code[pc] <;> simp [ins,mark,← Selection.members_live] at valid ⊢
      exact validated valid (List.contains_iff_mem.mpr mem)⟩
  else empty callee proc

private def analyzeUses (callee : Callees) (proc : CheckedProc) (g : Uses) : Plan callee proc := Id.run do
  let first := proc.decl.args.length
  let mut mask := Array.replicate first false
  for s in proc.decl.locals do mask := mask.push (s.ty == .word)
  let mut wide := []
  for i in [first:mask.size] do
    if live mask i && !(g.definitions[i]?.getD []).all (keepsWrite (live mask) i) then
      wide := i :: wide
  mask := removeWide g (mask.size + g.edges) wide mask
  if mask.contains true then return verify callee proc mask
  return empty callee proc

private def analyze (callee : Callees) (proc : CheckedProc) :=
  match index proc callee with
  | none => empty callee proc
  | some g => analyzeUses callee proc g

def Preserves (callee : Callees) (proc : CheckedProc) (safe : Array Bool) : Prop :=
  safe.size = proc.decl.args.length ∧ ∃ c : Plan callee proc,
    ∀ j, safe[j]? = some true → allowed proc (j :: c.slots) callee j = true

/-- No formal bounds are assumed for the local analysis. Each candidate
    may additionally rely on its own incoming value being narrow. -/
private def arguments (callee : Callees) (proc : CheckedProc) : Option {safe // Preserves callee proc safe} := do
  guard (proc.decl.nativeLeaf.isNone && !proc.code.isEmpty)
  let g ← index proc callee
  let c := analyzeUses callee proc g
  let candidate := fun j i => decide (i = j) || c.selected.contains i
  let safe := Array.ofFn fun j : Fin proc.decl.args.length =>
    (g.definitions[j.val]?.getD []).all (keepsWrite (candidate j.val) j.val)
  if ok : proc.code.all (fun
      | .step op .. => validates candidate (fun j => safe[j]?.getD false) (writes callee op)
      | _ => true) then
    return ⟨safe,by
      refine ⟨by simp [safe],c,?_⟩
      intro j mark
      apply Array.all_eq_true.mpr
      intro pc bound
      have valid := Array.all_eq_true.mp ok pc bound
      cases ins : proc.code[pc] <;> simp [ins] at valid ⊢
      have same : (j :: c.slots).contains = candidate j := by
        funext i
        simp [candidate,Plan.slots,← Selection.members_live]
      rw [same]
      exact validated valid (by simp [mark])⟩
  else none

private abbrev Table := Std.HashMap String (Thunk (Option (Array Bool)))

abbrev Summaries := Thunk Table

private def Table.lookup (table : Table) : Callees :=
  fun name => table[name]?.bind (·.get)

private def summary (calls : Callees) (q : CheckedProc) :=
  (arguments calls q).map Subtype.val

private def dependencies (table : Table) (calls : List (String × List Ty)) : Table :=
  calls.foldr (fun call kept => match table[call.1]? with
    | some row => kept.insert call.1 row
    | none => kept) {}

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
def Sound (p : Checked) (guarantee : CheckedProc → Array Bool → Prop) (f : Callees) :=
  ∀ {name q safe}, p.procs.find? (·.decl.name == name) = some q → f name = some safe → guarantee q safe

private theorem dependencies_sound {table : Table} (h : Sound p guarantee table.lookup) (calls) :
    Sound p guarantee (dependencies table calls).lookup := by
  intro name proc safe found got
  apply h found
  induction calls with
  | nil => simp [dependencies,Table.lookup] at got
  | cons call calls ih =>
    cases row : table[call.1]? with
    | none => apply ih; simpa [dependencies,row] using got
    | some v =>
      by_cases same : call.1 = name
      · subst name; simpa [Table.lookup,dependencies,row,Std.HashMap.getElem?_insert] using got
      · apply ih; simpa [Table.lookup,dependencies,row,same,Std.HashMap.getElem?_insert] using got

/-- Lift a guarantee from one checked summary to the whole call index. -/
theorem summaries_sound (p : Checked)
    (step : ∀ {f q safe}, Sound p guarantee f → Preserves f q safe → guarantee q safe) :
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
      exact step (dependencies_sound ih _) cert.property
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

private def plan (f : Callees) (proc : CheckedProc) : Plan f proc :=
  if proc.code.any (fun
    | .step (.bin .shr _ (.reg _) (.lit _)) .. => true
    | .step (.bin .bor ..) .. | .step (.bin .xor ..) .. => true
    | ins => (accumulator? ins).isSome) then analyze f proc else empty f proc

def selectWith (index : Summaries) (proc : CheckedProc) := (plan index.lookup proc).selected

def select (p : Checked) (proc : CheckedProc) := selectWith (summaries p) proc

theorem selected_local (hit : i ∈ select graph proc) : proc.decl.args.length ≤ i :=
  (plan (summaries graph).lookup proc).localSlot i hit

theorem selected_closed (hit : i ∈ select p q) :
    allowed q (select p q).toList (summaries p).lookup i = true :=
  (plan (summaries p).lookup q).closed i hit

/-- A closed set of locals whose word values fit the 32-bit datapath.
    This analysis uses the procedure alone, so external replies can
    supply arbitrary values to their listed arguments. -/
abbrev Locals (proc : CheckedProc) := Plan unknown proc

def locals (proc : CheckedProc) : Locals proc := analyze unknown proc

def Locals.upper? (c : Locals proc) : Arg → Option Nat
  | .lit n => some n.toNat
  | .reg i => if c.selected.contains i then some (2^32-1) else none

end Vive.Core.WordNarrow
