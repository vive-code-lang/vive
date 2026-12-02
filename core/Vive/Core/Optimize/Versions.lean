-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Flow
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.Loops.Projection
import Vive.Analysis.RangeVersion

namespace Vive.Core.Optimizer

open Vive.Analysis

inductive Guard where
  | iteration (guard : LoopVersion.Guard)
  | entry (guard : RangeVersion.Guard)

def Guard.conditions : Guard → Elision.Row
  | .iteration g => (Elision.Rule.order (.reg g.index) g.limit 1).before ::
      g.owners.map (fun owner => .within owner (.reg g.index) 1)
  | .entry g => [(Elision.Rule.order (.reg g.index) g.limit 0).before,
      .within g.owner g.limit 1,.within g.owner (.reg g.index) 1]

def Guard.scope (g : Guard) (r : Loops.Projection) : Elision.Scope :=
  ⟨r.first,g.conditions,r.contains⟩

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
  sites : Elision.Sites p .opaque (guard.scope region)

def Version.unchecked (v : Version p) (pc : Nat) := v.sites.pcs.contains pc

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
    (base : Array Bool) (iteration reversed : Bool) : Option (Version p) := do
  let pc := r.header
  let test ← Test.read? p pc
  let live := fun s => p.occupiedAt pc s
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
  let claims := members.filter fun k => (p.code[k]?.bind Access.atInstr).isSome
  let sites := Elision.selectSites p .opaque (g.val.scope region.val) {} claims
  let plan : Version p := ⟨pc,region.val,g.val,region.property.symm ▸ g.property,sites⟩
  let count := members.countP fun k => !base[k]?.getD false && plan.unchecked k
  guard (if iteration then count ≥ 2 else count > 0)
  return plan

/-- Each header offers its own guarded version. Sparse membership, local solver
    numbering and exits all refer to this particular natural loop. -/
def loopVersions (p : CheckedProc) (info : Loops.Info p) (base : Array Bool) :
    List (Version p) :=
  let slots := p.decl.slots.toArray
  if info.regions.isEmpty || !slots.any (·.ty == .owner) then [] else
    info.regions.toList.flatMap fun r =>
      let tryGuard := version p r slots base
      (tryGuard true false).toList ++ (tryGuard true true).toList ++ (tryGuard false false).toList

end Vive.Core.Optimizer
