-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Instructions
import Vive.Core.Parallel.Site
import Vive.Core.Typing.Objects
import Vive.Core.IR.ControlFlow
import Vive.Core.Check.LoanLiveness
import Vive.Analysis.Indexed.Matching

namespace Vive.Core.Reference.OctetLifetime
open Interleaving

variable {p : Checked} {q : CheckedProc} {pc : Nat}

def uses (q : CheckedProc) := q.code.any fun ins => ins matches .step (.lend ..) .. | .step (.restore ..) ..

/-- All edges of one procedure share the same lenders and incoming slots.
    Each edge checks the proposed association and outstanding set. -/
structure Plan where
  proc : CheckedProc
  lenders : Std.HashMap Nat Check.LoanLiveness.Lender
  inputs : List Nat
  live : Array (List Nat)

def source (t : Plan) (i : Nat) := t.lenders[i]?.elim i (·.root)

def elements? (t : Plan) (i : Nat) : Option (LoanExtent × Ty) :=
  let layout := t.lenders[i]?.map fun l => (l.extent,l.elem)
  layout.filter fun (extent,elem) => 0 < (extent.element elem).layout.size

/-- A lease is outstanding before a reachable return and after its
    issuance. The plan checks the proposed set on every edge. -/
def table (q : CheckedProc) : Plan :=
  let lenders := q.code.foldl Check.LoanLiveness.collectLender {}
  let live := if lenders.isEmpty then #[] else
    let masks := backwardBits q.code fun pc state =>
      let op := q.code[pc]!
      let mask := op.successors.foldl (fun b i => b ||| state[i]!) 0
      match op with
      | .step (.lend i ..) .. => BitMask.without mask (BitMask.bit i)
      | .step (.restore _ i ..) .. => mask ||| BitMask.bit i
      | _ => mask
    masks.map (BitMask.indices q.decl.slots.length)
  ⟨q,lenders,Analysis.Indexed.matching q.decl.args Schedule.incoming,live⟩

def atSite (t : Plan) (i : Nat) := t.live[i]?.getD []
def active (q : CheckedProc) := atSite (table q)

/-- A live loan holds both its descriptor and the original storage. -/
def Watched (t : Plan) (live : List Nat) (i : Nat) :=
  i ∈ t.inputs ∨ i ∈ live ∨ ∃ j ∈ live, source t j = i

def stable (p : Checked) (t : Plan) (live : List Nat) (ins : Instr) :=
  let keeps := fun i => Schedule.preserves p t.proc.decl i ins
  t.inputs.all keeps && live.all (fun i => keeps i && keeps (source t i))

theorem stable_at (ok : stable p t live ins) (member : Watched t live i) :
    Schedule.preserves p t.proc.decl i ins := by
  obtain ⟨inputs,loans⟩ := Bool.and_eq_true_iff.mp ok
  rcases member with arg | view | ⟨j,held,rfl⟩
  · exact List.all_eq_true.mp inputs i arg
  · exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp loans i view)).1
  · exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp loans j held)).2

def entering (t : Plan) (before after : List Nat) (i root : Nat) :=
  i < t.proc.decl.slots.length ∧ i ≠ root ∧ source t i = root ∧ i ∈ after ∧ before = after.filter (· != i)
instance (t b a i root) : Decidable (entering t b a i root) := by unfold entering; infer_instance

def retiring (t : Plan) (before after : List Nat) (i root : Nat) (edit : Bool) :=
  source t i = root ∧ edit = t.proc.decl.slots[i]!.ty.isExclusiveView ∧ i ∈ before ∧ after = before.filter (· != i)
instance (t b a i root edit) : Decidable (retiring t b a i root edit) := by unfold retiring; infer_instance

def transfer (p : Checked) (t : Plan) (before after : List Nat) (op : Op) (y n : Nat) : Bool :=
  let site : Instr := .step op y n
  match op with
  | .lend i root count elem =>
    decide (elements? t i = some (count,elem) ∧ entering t before after i root) && stable p t before site
  | .restore root i count elem edit =>
    decide (elements? t i = some (count,elem) ∧ retiring t before after i root edit) && stable p t after site
  | _ => before == after && stable p t before site

def arm (p : Checked) (t : Plan) (live : List Nat) (c : Parallel.Arm) :=
  stable p t live (.step (.call c.name [] c.slots []) 0 0)

def worker (p : Checked) (t : Plan) (pc : Nat) (site : Parallel.Site) :=
  let live := atSite t pc
  arm p t live site.left && arm p t live site.right &&
    decide (∀ l r : Bool, atSite t (site.continuation l r) = live)

def dispatch (p : Checked) (t : Plan) (pc : Nat) : Op → Bool
  | .call name _ xs _ => (p.findProc? name).any (fun child => xs.length == child.decl.args.length)
  | .joinStart => (Parallel.site t.proc pc).toOption.any (worker p t pc)
  | _ => true

def instruction (p : Checked) (t : Plan) (pc : Nat) : Instr → Bool
  | .ret _ => atSite t pc == []
  | .fault => true
  | .jump next => atSite t pc == atSite t next
  | .step op y n =>
    let yes := atSite t y
    let no := atSite t n
    let permitted := fun after => transfer p t (atSite t pc) after op y n
    dispatch p t pc op && permitted yes && (yes == no || permitted no)

def scope (p : Checked) (t : Plan) : Prop :=
  atSite t 0 = [] ∧ Schedule.publishes t.proc ∧ ∀ pc : Fin t.proc.code.size, instruction p t pc.val t.proc.code[pc.val]
instance (p t) : Decidable (scope p t) := by unfold scope; infer_instance
abbrev Body (p : Checked) (q : CheckedProc) := scope p (table q)
def Covers (p : Checked) := ∀ q ∈ p.procs, Body p q
instance (p) : Decidable (Covers p) := by unfold Covers; infer_instance

theorem active_nodup (q : CheckedProc) (pc : Nat) : (active q pc).Nodup := by
  unfold active atSite table
  dsimp only
  split
  · simp
  · rw [Array.getElem?_map]
    generalize (backwardBits q.code _)[pc]? = mask
    cases mask with
    | none => simp
    | some value =>
      simp only [Option.map_some',Option.getD_some]
      exact List.Pairwise.filter _ List.nodup_range

theorem Covers.body (all : Covers p) (found : p.findProc? name = some q) : Body p q :=
  all q (List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ found))

theorem Body.at (h : Body p q) (site : q.code[pc]? = some ins) :
    instruction p (table q) pc ins := by
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  exact h.2.2 ⟨pc,inside⟩

theorem Body.route (h : Body p q) (site : q.code[pc]? = some (.step op y n)) :
    dispatch p (table q) pc op := ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h.at site)).1).1)

theorem Body.edge (h : Body p q) (site : q.code[pc]? = some (.step op y n)) (ok : Bool) :
    transfer p (table q) (active q pc) (active q (if ok then y else n)) op y n := by
  obtain ⟨both,no⟩ := Bool.and_eq_true_iff.mp (h.at site)
  have yes := (Bool.and_eq_true_iff.mp both).2
  cases ok
  · rcases Bool.or_eq_true_iff.mp no with same | other
    · rw [beq_iff_eq.mp same] at yes
      exact yes
    · exact other
  · exact yes

def staticStep : Op → Bool
  | .lend .. | .restore .. => false
  | _ => true

theorem steady (same : staticStep op) (law : transfer p (table q) before after op y n) :
    before = after ∧ stable p (table q) before (.step op y n) := by
  unfold transfer at law
  dsimp only at law
  split at law <;> try contradiction
  simpa only [Bool.and_eq_true,beq_iff_eq] using law

theorem Body.done (h : Body p q) (site : q.code[pc]? = some (.ret tag)) : active q pc = [] :=
  beq_iff_eq.mp (h.at site)

theorem Body.jump (h : Body p q) (site : q.code[pc]? = some (.jump j)) : active q pc = active q j :=
  beq_iff_eq.mp (h.at site)

end Vive.Core.Reference.OctetLifetime
