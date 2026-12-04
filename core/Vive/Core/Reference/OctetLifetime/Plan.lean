-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Backing
import Vive.Core.IR.ControlFlow

namespace Vive.Core.Reference.OctetLifetime
open Interleaving

variable {p : Checked} {q : CheckedProc} {pc : Nat}

def uses (q : CheckedProc) := q.code.any fun ins => match ins with
  | .step op .. => op.lend?.isSome || op.restore?.isSome
  | _ => false

/-- Recover the association between each materialized view and the
    source slot. Every issuance and return in the body checks it. -/
def source (q : CheckedProc) (i : Nat) := (q.code.toList.findSome? fun
  | .step (.lendOctets dst src) .. | .step (.object (.lend dst src ..)) .. => if i = dst then some src else none
  | _ => none).getD i

/-- The issued descriptor contains the resolved layout of a nominal element.
    One logical element must occupy at least one byte of its region. -/
def elements? (q : CheckedProc) (i : Nat) : Option (LoanExtent × Ty) :=
  let issued := q.code.toList.findSome? fun
    | .step (.object (.lend dst _ extent elem)) .. => if i = dst then some (extent,elem) else none
    | _ => none
  issued.filter fun (extent,elem) => 0 < (extent.element elem).layout.size

/-- Count a temporary in bytes even when its descriptor counts elements. -/
def physical (q : CheckedProc) (i : Nat) (v : ByteView) : ByteView :=
  {v with length := (elements? q i).elim v.length (fun a => v.length * (a.1.element a.2).layout.size)}

/-- A lease is outstanding before a reachable return and after its
    issuance. The plan checks the proposed set on every edge. -/
def table (q : CheckedProc) : Array (List Nat) :=
  if !uses q then #[] else
    let masks := backwardBits q.code fun pc state =>
      let op := q.code[pc]!
      let mask := op.successors.foldl (fun b i => b ||| state[i]!) 0
      match op with
      | .step (.lendOctets i _) .. | .step (.object (.lend i ..)) .. => mask ^^^ (mask &&& (1 <<< i))
      | .step (.returnOctets i ..) .. | .step (.object (.restore _ i ..)) .. => mask ||| (1 <<< i)
      | _ => mask
    let indices := List.range q.decl.slots.length
    masks.map (fun mask => if mask == 0 then [] else indices.filter mask.testBit)

def atSite (ids : Array (List Nat)) (i : Nat) := ids[i]?.getD []
def active (q : CheckedProc) := atSite (table q)

def watched (q : CheckedProc) (live : List Nat) :=
  (List.range q.decl.args.length).filter (Schedule.descriptor q) ++ live ++ live.map (source q)

def fixed (p : Checked) (q : CheckedProc) (i y n : Nat) : Op → Bool
  | .lendOctets dst .. | .returnOctets _ dst _ => dst != i
  | .endLoans ids => !ids.contains i
  | op => Schedule.preserves p q.decl i (.step op y n)

def keeps (p : Checked) (q : CheckedProc) (i : Nat) : Instr → Bool
  | .step op y n => fixed p q i y n op
  | _ => true

def stable (p : Checked) (q : CheckedProc) (live : List Nat) (ins : Instr) :=
  (watched q live).all (fun i => keeps p q i ins)

def entering (q : CheckedProc) (before after : List Nat) (i root : Nat) :=
  i < q.decl.slots.length ∧ i ≠ root ∧ source q i = root ∧ i ∈ after ∧ before = after.filter (· != i)
instance (q b a i root) : Decidable (entering q b a i root) := by unfold entering; infer_instance

def retiring (q : CheckedProc) (before after : List Nat) (i root : Nat) (edit : Bool) :=
  source q i = root ∧ edit = q.decl.slots[i]!.ty.isExclusiveView ∧ i ∈ before ∧ after = before.filter (· != i)
instance (q b a i root edit) : Decidable (retiring q b a i root edit) := by unfold retiring; infer_instance

def transfer (p : Checked) (q : CheckedProc) (before after : List Nat) (op : Op) (y n : Nat) : Bool :=
  let site : Instr := .step op y n
  match op with
  | .lendOctets i root => decide (elements? q i = none ∧ entering q before after i root) && stable p q before site
  | .returnOctets i root edit => decide (elements? q i = none ∧ retiring q before after i root edit) && stable p q after site
  | .object (.lend i root count elem) =>
    decide (elements? q i = some (count,elem) ∧ entering q before after i root) && stable p q before site
  | .object (.restore root i count elem edit) =>
    decide (elements? q i = some (count,elem) ∧ retiring q before after i root edit) && stable p q after site
  | _ => before == after && stable p q before site

def arm (p : Checked) (q : CheckedProc) (live : List Nat) (c : Parallel.Arm) :=
  stable p q live (.step (.call c.name [] c.slots []) 0 0)

def worker (p : Checked) (q : CheckedProc) (ids : Array (List Nat)) (pc : Nat) (site : Parallel.Site) :=
  let live := atSite ids pc
  arm p q live site.left && arm p q live site.right &&
    decide (∀ l r : Bool, atSite ids (site.continuation l r) = live)

def dispatch (p : Checked) (q : CheckedProc) (ids : Array (List Nat)) (pc : Nat) : Op → Bool
  | .call name _ xs _ => (p.findProc? name).any (fun child => xs.length == child.decl.args.length)
  | .joinStart => (Parallel.site q pc).toOption.any (worker p q ids pc)
  | _ => true

def instruction (p : Checked) (q : CheckedProc) (ids : Array (List Nat)) (pc : Nat) : Instr → Bool
  | .ret _ => atSite ids pc == []
  | .fault => true
  | .jump next => atSite ids pc == atSite ids next
  | .step op y n =>
    let permitted := fun k => transfer p q (atSite ids pc) (atSite ids k) op y n
    dispatch p q ids pc op && permitted y && permitted n

def publishes (q : CheckedProc) :=
  q.decl.nativeLeaf.isNone || q.decl.args.all (fun s => !(s.live && (s.ty.isMemoryView || s.ty.isTypedView)) ||
    (q.decl.liveOnExit true s && q.decl.liveOnExit false s))

def scope (p : Checked) (q : CheckedProc) (ids : Array (List Nat)) : Prop :=
  atSite ids 0 = [] ∧ publishes q ∧ ∀ pc : Fin q.code.size, instruction p q ids pc.val q.code[pc.val]
instance (p q ids) : Decidable (scope p q ids) := by unfold scope; infer_instance
abbrev Body (p : Checked) (q : CheckedProc) := scope p q (table q)
def Covers (p : Checked) := ∀ q ∈ p.procs, Body p q
instance (p) : Decidable (Covers p) := by unfold Covers; infer_instance

theorem active_nodup (q : CheckedProc) (pc : Nat) : (active q pc).Nodup := by
  unfold active atSite table
  split
  · simp
  · dsimp only
    rw [Array.getElem?_map]
    generalize (backwardBits q.code _)[pc]? = mask
    cases mask with
    | none => simp
    | some value =>
      simp only [Option.map_some',Option.getD_some]
      split <;> first | exact List.nodup_nil | exact List.Pairwise.filter _ List.nodup_range


theorem Covers.body (all : Covers p) (found : p.findProc? name = some q) : Body p q :=
  all q (List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ found))

theorem Body.at (h : Body p q) (site : q.code[pc]? = some ins) :
    instruction p q (table q) pc ins := by
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  exact h.2.2 ⟨pc,inside⟩

theorem Body.route (h : Body p q) (site : q.code[pc]? = some (.step op y n)) :
    dispatch p q (table q) pc op := ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h.at site)).1).1)

theorem Body.edge (h : Body p q) (site : q.code[pc]? = some (.step op y n)) (ok : Bool) :
    transfer p q (active q pc) (active q (if ok then y else n)) op y n := by
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp (h.at site)
  cases ok
  · exact no
  · exact (Bool.and_eq_true_iff.mp yes).2

theorem Body.arity (h : Body p q) (site : q.code[pc]? = some (.step (.call name ts ids ws) y n))
    (called : Machine.findProc p name = .ok child) : ids.length = child.decl.args.length := by
  simpa only [dispatch,Hosted.found called,Option.any_some,beq_iff_eq] using h.route site

def staticStep : Op → Bool
  | .lendOctets .. | .returnOctets .. | .object (.lend ..) | .object (.restore ..) => false
  | _ => true

theorem steady (same : staticStep op) (law : transfer p q before after op y n) :
    before = after ∧ stable p q before (.step op y n) := by
  unfold transfer at law
  dsimp only at law
  split at law <;> try contradiction
  simpa only [Bool.and_eq_true,beq_iff_eq] using law

theorem Body.done (h : Body p q) (site : q.code[pc]? = some (.ret tag)) : active q pc = [] :=
  beq_iff_eq.mp (h.at site)

theorem Body.jump (h : Body p q) (site : q.code[pc]? = some (.jump j)) : active q pc = active q j :=
  beq_iff_eq.mp (h.at site)

end Vive.Core.Reference.OctetLifetime
