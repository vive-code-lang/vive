-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Access
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.Loops.Projection
import Vive.Analysis.RangeVersion

namespace Vive.Core.Optimizer

open Vive.Analysis

inductive Guard where
  | iteration (guard : LoopVersion.Guard)
  | entry (guard : RangeVersion.Guard)

/-- Keep the closed solution with the exact guarded region it was solved on. -/
inductive VersionFacts (graph : Bounds.Graph) : Guard → Type where
  | iteration (g : LoopVersion.Guard) (table : Array (Option Bounds.Facts))
      (closed : Bounds.solve graph g.facts = some table) : VersionFacts graph (.iteration g)
  | entry (g : RangeVersion.Guard) (table : Array (Option Cursor.Facts))
      (closed : Cursor.solve g.domain graph (g.seed g.domain) = some table) : VersionFacts graph (.entry g)

private def VersionFacts.solve (graph : Bounds.Graph) : (guard : Guard) → Option (VersionFacts graph guard)
  | .iteration g => match h : Bounds.solve graph g.facts with
    | some facts => some (.iteration g facts h)
    | none => none
  | .entry g => match h : Cursor.solve g.domain graph (g.seed g.domain) with
    | some facts => some (.entry g facts h)
    | none => none

def VersionFacts.admits (facts : VersionFacts graph gating) (pc owner : Nat) (index : Arg) : Bool :=
  match facts with
  | .iteration _ table _ => (table[pc]?).join.any (Bounds.proves · owner index)
  | .entry g table _ => (table[pc]?).join.any fun f => g.domain.read f (.word index) (.size owner) == .strict

def VersionFacts.Holds (facts : VersionFacts graph gating) (start : System.State) : Prop :=
  match facts with
  | .iteration g .. => Bounds.Holds g.facts start
  | .entry g .. => Cursor.Valid g.domain (g.seed g.domain) start

theorem VersionFacts.sound (facts : VersionFacts graph gating) (entered : facts.Holds initial)
    (trace : Visit (Bounds.Step graph) initial pc x) (arg : ∃ w, index.eval x = some w)
    (elided : facts.admits pc owner index = true) : Bounds.InBounds x owner index := by
  cases facts with
  | iteration g table closed =>
    change (table[pc]?).join.any (Bounds.proves · owner index) = true at elided
    cases atPC : (table[pc]?).join with
    | none => rw [atPC] at elided; contradiction
    | some f => rw [atPC] at elided; exact Bounds.inBounds_on_visit closed entered trace atPC elided
  | entry g table closed =>
    change (table[pc]?).join.any (fun f => g.domain.read f (.word index) (.size owner) == .strict) = true at elided
    cases atPC : (table[pc]?).join with
    | none => rw [atPC] at elided; contradiction
    | some f => rw [atPC] at elided; exact Cursor.inBounds_on_visit closed entered trace atPC (beq_iff_eq.mp elided) arg

/-- The guard either enters at the actual equality header or predicts a
    comparison edge using the original operands in their original order. -/
inductive Admission (p : CheckedProc) (header first : Nat) : Guard → Prop where
  | iteration (g : LoopVersion.Guard) (cmp : Cmp) (reversed : Bool) (yes no : Nat)
      (located : let args := LoopVersion.ordered reversed (.reg g.index) g.limit
        p.code[header]? = some (.step (.cmp cmp args.1 args.2) yes no))
      (edge : (if LoopVersion.prefixArm cmp reversed then yes else no) = first) :
      Admission p header first (.iteration g)
  | entry (g : RangeVersion.Guard) (yes no : Nat)
      (located : p.code[header]? = some (.step (.cmp .eq (.reg g.index) g.limit) yes no))
      (atHeader : first = header) : Admission p header first (.entry g)

structure Version (p : CheckedProc) where
  header : Nat
  region : Loops.Projection
  guard : Guard
  admission : Admission p header region.first guard
  private inputs : InputPlan
  private summary : EffectPlan
  private source : Bounds.Graph
  private origin : source = effects p inputs summary .extent
  private facts : VersionFacts (region.graph source) guard

def Version.unchecked (v : Version p) (pc : Nat) := (v.region.position? pc).any fun i =>
  (p.code[pc]?.bind Access.atInstr).any fun a => a.width == 1 && v.facts.admits i a.owner a.index

theorem Version.unchecked_sound (v : Version p) (entered : v.facts.Holds start)
    (path : v.region.Path (effects p v.inputs v.summary .extent) start pc x)
    (atPC : p.code[pc]?.bind Access.atInstr = some a)
    (argument : ∃ w, a.index.eval x = some w) (elided : v.unchecked pc = true) :
    a.width = 1 ∧ Bounds.InBounds x a.owner a.index := by
  rw [← v.origin] at path
  obtain ⟨i,loc,visit⟩ := path.visit
  have h : a.width = 1 ∧ v.facts.admits i a.owner a.index = true := by
    simpa [unchecked,loc,atPC] using elided
  exact ⟨h.1,v.facts.sound entered visit argument h.2⟩

private def clonable : Instr → Bool
  | .jump _ | .ret _ => true
  | .step op .. => (op matches .set .. | .countZeros .. | .bin .. | .cmp .. | .load .. | .store .. | .drop .. | .clear ..)
  | _ => false

/-- Only instructions reached in the guarded copy can benefit from it. An
    opaque instruction resumes at its original PC, even inside a natural loop. -/
private def reachable (p : CheckedProc) (r : Loops.Region) (first : Nat) (iteration : Bool) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut queue := [first]
  while true do
    let pc :: rest := queue | break
    queue := rest
    if (iteration && pc == r.header) || !r.contains pc || seen.contains pc then continue
    let ins := p.code[pc]!
    unless clonable ins do continue
    seen := seen.insert pc
    queue := Instr.successors ins ++ queue
  return r.members.filter seen.contains

private structure Test (p : CheckedProc) (pc : Nat) where
  cmp : Cmp
  a : Arg
  b : Arg
  yes : Nat
  no : Nat
  source : p.code[pc]? = some (.step (.cmp cmp a b) yes no)

private def Test.read? (p : CheckedProc) (pc : Nat) : Option (Test p pc) :=
  match source : p.code[pc]? with
  | some (.step (.cmp cmp a b) yes no) => some ⟨cmp,a,b,yes,no,source⟩
  | _ => none

private def operands (a b : Arg) (reversed : Bool) :
    Option { pair : Nat × Arg // LoopVersion.ordered reversed (.reg pair.1) pair.2 = (a,b) } :=
  match reversed,a,b with
  | false,.reg i,limit | true,limit,.reg i => some ⟨(i,limit),rfl⟩
  | _,_,_ => none

private def version (p : CheckedProc) (r : Loops.Region) (slots : Array Slot)
    (inputs : InputPlan) (summary : EffectPlan) (base : Array Bool) (graph : Thunk Bounds.Graph)
    (origin : graph.get = effects p inputs summary .extent) (iteration reversed : Bool) : Option (Version p) := do
  let pc := r.header
  let test ← Test.read? p pc
  let live := fun s => (p.occupied[pc]?.getD 0).testBit s
  let ⟨(i,limit),order⟩ ← operands test.a test.b reversed
  let index : Arg := .reg i
  if let .reg j := limit then guard (live j)
  guard (live i && limit != index)
  let taken := if LoopVersion.prefixArm test.cmp reversed then test.yes else test.no
  let first := if iteration then taken else pc
  guard (r.contains taken && taken != pc)
  unless iteration do guard (!r.contains test.yes)
  let members := reachable p r first iteration
  let owners := members.toList.filterMap fun k => do
    guard (!base[k]?.getD false)
    let a ← p.code[k]?.bind Access.atInstr
    guard (a.width == 1 && a.index == index && live a.owner && (slots[a.owner]?).any (·.ty == .owner))
    return a.owner
  let g ← (show Option { g : Guard // Admission p pc first g } from do
    if isIteration : iteration then
      guard (owners.length ≥ 2)
      let g : LoopVersion.Guard := ⟨i,limit,owners.eraseDups⟩
      return ⟨.iteration g,.iteration g test.cmp reversed test.yes test.no
        (by change p.code[pc]? = some (.step (.cmp test.cmp _ _) _ _); rw [order]; exact test.source)
        (by simp [first,taken,isIteration])⟩
    else
      let owner ← owners.head?
      if entry : reversed = false ∧ test.cmp = .eq then
        let g : RangeVersion.Guard := ⟨i,limit,owner⟩
        have inputs : (index,limit) = (test.a,test.b) := by simpa [entry.1,LoopVersion.ordered,index] using order
        have left := (Prod.mk.inj inputs).1
        have right := (Prod.mk.inj inputs).2
        return ⟨.entry g,.entry g test.yes test.no
          (by simpa [entry.2,← left,← right,g,index] using test.source)
          (by simp [first,isIteration])⟩
      none)
  let region ← Loops.Projection.ofPCs first members
  let facts ← VersionFacts.solve (region.val.graph graph.get) g.val
  let plan : Version p := ⟨pc,region.val,g.val,region.property.symm ▸ g.property,inputs,summary,graph.get,origin,facts⟩
  let count := members.countP fun k => !base[k]?.getD false && plan.unchecked k
  guard (if iteration then count ≥ 2 else count > 0)
  return plan

/-- Each header offers its own guarded version. Sparse membership, local solver
    numbering and exits all refer to this particular natural loop. -/
def loopVersions (p : CheckedProc) (info : Loops.Info p) (inputs : InputPlan) (summary : EffectPlan) (base : Array Bool) :
    List (Version p) :=
  let slots := p.decl.slots.toArray
  if info.regions.isEmpty || !slots.any (·.ty == .owner) then [] else
    let graph := Thunk.mk fun _ => effects p inputs summary .extent
    info.regions.toList.flatMap fun r =>
      let tryGuard := version p r slots inputs summary base graph rfl
      (tryGuard true false).toList ++ (tryGuard true true).toList ++ (tryGuard false false).toList

end Vive.Core.Optimizer
