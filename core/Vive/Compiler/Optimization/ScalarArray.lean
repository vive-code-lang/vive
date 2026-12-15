-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.ScalarArray.Edits
import Vive.Compiler.Optimization.Borrows
import Vive.Compiler.Optimization.Dispatch

/-! Follow the correspondence between inline array cells and private
    scalar slots through the selected graph. A join keeps only bindings
    valid on every incoming edge. Check the proposal one label at a time. -/

namespace Vive.Compiler.Optimization.ScalarArray
open Core Reference Correspondence.Frame

/-- A default initializer can replace one array fill. The projection
    that uses its scalar destination proposes which index to track. -/
private def defaultIndex (p : CheckedProc) (root dst : Nat) : Option Nat :=
  p.code.findSome? fun
    | .step (.borrowCell ref src (.lit k)) yes _ => do
      guard (src == root)
      let .step (.scalar d (.project r _)) .. ← p.code[yes]? | none
      guard (d == dst && r == ref)
      return k.toNat
    | _ => none

private def copy? (p : CheckedProc) (r : Row) (i : Instr) (c : Copy) (d yes no : Nat) :
    Option (Edit r i (.step (c.op d) yes no)) :=
  match i with
  | .step op y n =>
    if h : yes = y ∧ no = y then by rw [h.1,h.2]; exact save op y n
    else none
  | _ => none
where
  save (op : Op) (y n : Nat) : Option (Edit r (.step op y n) (.step (c.op d) y y)) :=
    match op with
    | .object (.fill root src count) => do
      return (fill r root (← defaultIndex p root d) src count y n).save d c
    | .exchange root (.lit k) item => some ((exchange r root k item y n).save d c)
    | .scalar dst (.project ref ⟨true,[]⟩) =>
      match hit : home? r.bindings ref none with
      | some home => if eq : d = dst then some (eq.symm ▸ projectCopy r dst ref home y n c hit) else none
      | none => none
    | _ => none

/-- Every omitted instruction jumps to its original success edge. -/
private def omission? (r : Row) (y n : Nat) (op : Op) : Option (Edit r (.step op y n) (.jump y)) :=
  match op with
  | .object (.fill d src count) => some (fill r d 0 src count y n).omit
  | .clear d => some (clear r d y n)
  | .drop d => some (drop r d y n)
  | .borrowCell ref root (.lit k) =>
    match hit : home? r.bindings root (some k.toNat) with
    | some d => some (borrow r ref root k d y n hit)
    | none => none
  | .scalar d (.project ref ⟨true,[]⟩) =>
    if h : home? r.bindings ref none = some d then some (project r d ref y n h) else none
  | .exchange root (.lit k) item => some (exchange r root k item y n).omit
  | _ => none

private def edit? (p : CheckedProc) (r : Row) (i j : Instr) : Option (Edit r i j) :=
  match j,i with
  | .jump to_,.step op y n =>
    if h : to_ = y then h.symm ▸ omission? r y n op else none
  | .step (.scalar d (.copy src)) y n,i => copy? p r i (.scalar src) d y n
  | .step (.set d a) y n,i => copy? p r i (.word a) d y n
  | _,_ => none

structure Facts extends Row where
  copies : Homes.Facts
  deriving DecidableEq

private def empty : Facts := ⟨⟨[],[]⟩,[]⟩

private def join (x y : Facts) : Facts :=
  let hidden := Flow.joinSlots x.hidden y.hidden
  let bindings := Analysis.FactRules.join x.bindings y.bindings
  ⟨⟨hidden,bindings⟩,Analysis.FactRules.join x.copies y.copies⟩

structure Table where
  source : CheckedProc
  forwards : Bool
  get : Nat → Facts
  entry : (get 0).bindings = [] ∧ (get 0).copies = []

def Table.positions (t : Table) : Positions := fun pc => (t.get pc).hidden

def Table.relation (table : Table) : Relation := fun pc s t =>
  (table.get pc).toRow.holds s t ∧ Homes.Holds (table.get pc).copies t

theorem Table.initial (t : Table) (s : Slots) : t.relation 0 s s :=
  ⟨⟨rfl,by simp [Held,t.entry.1]⟩,by simp [Homes.Holds,t.entry.2]⟩

private def unpassed (args : List Nat) (i : Nat) := !args.contains i

private def acrossCall (facts : Facts) (args : List Nat) : Facts :=
  let bindings := facts.bindings.filter fun b => unpassed args b.root && unpassed args b.home
  ⟨⟨facts.hidden,bindings⟩,Homes.filter (unpassed args) facts.copies⟩

/-- A replacement can be forwarded into another instruction. If only
    the cells and loans changed, no target copy table is needed. -/
private def forwards (a b : CheckedProc) : Bool := Id.run do
  for h : pc in [:b.code.size] do
    match a.code[pc]?,b.code[pc] with
    | some (.step (.exchange ..) ..),_ | some (.step (.object (.fill ..)) ..),_ => pure ()
    | some (.step op ..),.step other .. => if op != other then return true
    | some (.step (.cmp ..) ..),.jump _ => return true
    | _,_ => pure ()
  return false

def infer (a b : CheckedProc) (ordinaryEdges : Nat → Hidden → List (Nat × Hidden)) : Option Table := do
  let forward := forwards a b
  let width := b.decl.slotCount
  let rows ← Flow.propose b.code.size empty join fun pc facts => Id.run do
    let i := a.code[pc]?.getD .fault
    let j := b.code[pc]!
    if let .step (.call _ _ args _) .. := j then
      let kept := acrossCall facts args
      return j.successors.map (·,kept)
    let r := facts.toRow
    let copies := if forward then nextCopies width facts.copies j else []
    return match edit? a r i j with
    | some e => [(e.dest,⟨e.after,copies⟩)]
    | none =>
      let kept := retained r.bindings i j
      (ordinaryEdges pc r.hidden).map fun (k,h) => (k,⟨⟨h,kept⟩,copies⟩)
  let get := fun pc : Nat => rows[pc]?.join.getD empty
  if initial : (get 0).bindings = [] ∧ (get 0).copies = [] then some ⟨a,forward,get,initial⟩ else none

/-- Most blocks have a single predecessor and therefore the same row. -/
private def includes [BEq α] (have_ want : List α) :=
  have_ == want || want.all have_.contains

private theorem included [BEq α] [LawfulBEq α] {have_ want : List α}
    (ok : includes have_ want) : ∀ a ∈ want, a ∈ have_ := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · rw [eq_of_beq h]; exact fun _ found => found
  · exact fun a found => List.contains_iff_mem.mp (List.all_eq_true.mp h a found)

private def Facts.accepts (f : Facts) (bindings : Bindings) (copies : Homes.Facts) :=
  includes bindings f.bindings && includes copies f.copies

private theorem Table.arrival (t : Table) (ok : (t.get pc).accepts bs copies)
    (same : Agree (t.positions pc) a b) (held : Held bs a b) (copied : Homes.Holds copies b) :
    t.relation pc a b := by
  obtain ⟨bindings,aliases⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨⟨same,fun x h => held x (included bindings _ h)⟩,fun x h => copied x (included aliases _ h)⟩

def Table.resumes? (table : Table) (pc : Nat) (args : List Nat) (dst : Arm) :
    Option (PLift (Resumes table.positions table.relation pc args dst)) :=
  let kept := acrossCall (table.get pc) args
  if ok : ∀ status, (table.get (dst.dest status)).accepts kept.bindings kept.copies then
    some ⟨by
      intro status s t a b before left right same
      have outside {i} (stable : unpassed args i) : i ∉ args := by simpa [unpassed] using stable
      have held : Held kept.bindings a b := by
        intro elem hit
        obtain ⟨at_,both⟩ := List.mem_filter.mp hit
        obtain ⟨src,dst⟩ := Bool.and_eq_true_iff.mp both
        simpa only [Binding.holds,Binding.read,liveAt,left _ (outside src),right _ (outside dst)] using before.1.2 elem at_
      have copied : Homes.Holds kept.copies b := Homes.kept before.2 (fun i safe => right i (outside safe))
      exact table.arrival (ok status) same held copied⟩
  else none

private def Table.next (table : Table) (facts : Point) (copies : Homes.Facts) (j : Instr) :=
  if table.forwards then nextCopies facts.shape.get.size copies j else []

private theorem Table.copied (table : Table) (known : Optimization.Holds facts s)
    (pair : table.relation pc s t) (right : perform j policy t mem = .ok out) :
    Homes.Holds (table.next facts (table.get pc).copies j) out.slots := by
  unfold Table.next
  split
  next _ =>
    obtain ⟨_,shape⟩ := known.typed
    rw [shape.size,pair.1.1.size]
    exact copiedAt pair.2 right
  next _ => simp [Homes.Holds]

/-- A loop can leave the latest cell value in a hidden target slot.
    Prefer a visible copy for the frame comparison after the loop. -/
private def prefer (m : Hidden) : Nat × Arg → Nat × Arg
  | (d,.reg src) => if m.visible d && !m.visible src then (src,.reg d) else (d,.reg src)
  | pair => pair

private theorem preferred (held : Homes.Holds aliases t) :
    Homes.Holds (aliases.map (prefer m)) t := by
  intro _ hit
  obtain ⟨⟨d,a⟩,mem,rfl⟩ := List.mem_map.mp hit
  have eq := held _ mem
  cases a <;> try exact eq
  simp only [prefer]
  split <;> first | exact eq.symm | exact eq

private def Table.places (table : Table) (pc : Nat) (facts : Point) (i j : Instr) :
    Option (PLift (Action (table.relation pc) (visible table.positions) facts i j)) := do
  let r := table.get pc
  let source := extend facts r.copies r.hidden
  if let some h := checkPlaces r.hidden table.positions source i j then
    return ⟨h.down.left,h.down.right,fun known pair => h.down.step (extended known pair.1.1 pair.2) pair.1.1⟩
  match j with
  | .step op y n =>
    if ord : ordinary (.step op y n) then
      let aliases := r.copies.map (prefer r.hidden)
      let h ← checkPlaces r.hidden table.positions source i (.step (redirect aliases op) y n)
      return ⟨h.down.left,ord,fun known pair =>
        (h.down.step (extended known pair.1.1 pair.2) pair.1.1).results rfl (redirected (preferred pair.2)).symm⟩
    none
  | _ => none

def check (table : Table) (pc : Nat) (facts : Point) (i j : Instr) :
    Option (PLift (Action (table.relation pc) table.relation facts i j)) := do
  let r := table.get pc
  let copies := table.next facts r.copies j
  if let some e := edit? table.source r.toRow i j then
    let dst := table.get e.dest
    if ok : e.ready facts r.copies ∧ e.after.hidden.covered dst.hidden ∧ dst.accepts e.after.bindings copies then
      return ⟨e.left,e.right,fun known pair => by
        obtain ⟨_,_,left,right,same,held⟩ := e.runs ok.1 pair.2 known pair.1
        rw [left,right]
        exact .done (table.arrival ok.2.2 (same.widen ok.2.1) held (table.copied known pair right))⟩
  let step ← table.places pc facts i j
  let kept := retained r.bindings i j
  if ok : ∀ k ∈ j.successors, (table.get k).accepts kept copies then
    return ⟨step.down.left,step.down.right,by
      intro s t mem policy known pair
      have both := step.down.step (mem := mem) (policy := policy) known pair
      generalize left : perform i policy s mem = x at both ⊢
      generalize right : perform j policy t mem = y at both ⊢
      cases both with
      | error => exact .error
      | done same =>
        exact .done (table.arrival (ok _ (perform_successor right)) same
          (pair.1.2.retained left right) (table.copied known pair right))⟩
  none

end Vive.Compiler.Optimization.ScalarArray
