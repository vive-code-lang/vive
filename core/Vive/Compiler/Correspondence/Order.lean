-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Commands
import Vive.Compiler.Correspondence.Homes
import Vive.Compiler.Correspondence.Alignment

/-! Interpret typed, labelled commands before placement and SSA. A trace
    records the exact call or primitive effect at each step. Repacking
    fields and ending local loans have explicit rules. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference Analysis.Reachable

structure Program where
  script : Script
  context : Selection.Context
  graph : Checked
  schedule : Schedule script context graph

def Program.read (p : Program) (i : Nat) := p.schedule.code[i]?

/-- The only non-source operations on an edge concern local storage.
    In particular an inserted call, arithmetic operation or store is
    never justified by a liveness plan. -/
def transfer (s : Script) : Op → Bool
  | .pack parent fields | .unpack parent fields =>
    s.products.products.any (fun p => p.parent == parent && p.fields == fields) &&
    fields.zipIdx.all (fun (f,i) => s.frame.slots[f]?.bind (·.placeHome) == some (parent,i))
  | .endLoans is => is.all fun i =>
    i ≥ s.frame.args.length && s.frame.slots[i]?.any fun a => a.ty.isLoan && a.byteSource.isNone
  | .object (.restore root view count elem edit) =>
    s.frame.slots[view]?.any (fun a => a.ty.isExclusiveView == edit) &&
    s.forms.any fun stmt => match stmt with
      | .effect (.object (.lend v r n t)) _ => v == view && r == root && n == count && t == elem
      | _ => false
  | .returnOctets dst src edit =>
    s.frame.slots[dst]?.any (fun a => (a.ty == .mutbytes) == edit) &&
    s.forms.any fun stmt => match stmt with
      | .effect (.lendOctets d a) _ => d == dst && a == src
      | _ => false
  | _ => false

abbrev during (u : ReadUse) (i : Nat) := u.start < i ∧ i ≤ u.stop

def allowed (s : Script) (i : Nat) (op : Op) :=
  transfer s op && decide (∀ u ∈ s.loans ++ s.reads, during u i → Homes.stable op u.saved = true)

abbrev Outside (s : Script) (i : Nat) :=
  ∀ u ∈ s.calculations, i ≤ u.start ∨ u.stop ≤ i

deriving instance DecidableEq for IR.GrantSide, IR.GrantCut

def policyAt (d : Proc) (i : Nat) :=
  d.body[i]?.elim (false,none,none) fun line => (line.isolatedCall,line.effectLimit,line.grantCut)

def paths (graph : Checked) (physical : Op) (yes no : Nat × Nat) :=
  if Alignment.refusal graph graph physical then [yes,no] else [yes]

theorem path_mem (enabled : ok = false → Alignment.refusal g g physical = true) :
    (if ok then yes else no) ∈ paths g physical yes no := by
  cases ok <;> simp_all [paths]
  split <;> simp

inductive Relation (s : Program) (q : CheckedProc) (i pc : Nat) : List (Nat × Nat) → Prop where
  | halt (a : s.read i = some (.ret k)) (b : q.code[pc]? = some (.ret k)) : Relation s q i pc []
  | fault (a : s.read i = some .fault) (b : q.code[pc]? = some .fault) : Relation s q i pc []
  | jump (a : s.read i = some (.jump j)) (b : q.code[pc]? = some (.jump dst)) :
      Relation s q i pc [(j,dst)]
  | insertedJump (b : q.code[pc]? = some (.jump dst)) : Relation s q i pc [(i,dst)]
  | action (a : s.read i = some (.step original y n)) (b : q.code[pc]? = some (.step physical l r))
      (same : Homes.matchesOp (Homes.known q pc) original physical = true)
      (policy : policyAt s.script.frame i = policyAt q.decl pc) :
      Relation s q i pc (paths s.graph physical (y,l) (n,r))
  | rearrange (b : q.code[pc]? = some (.step op l l)) (local_ : allowed s.script i op = true ∧ Outside s.script i) :
      Relation s q i pc [(i,l)]

private def verify (s : Program) (q : CheckedProc) (i pc : Nat) (facts : Homes.Facts)
    (known : facts = Homes.known q pc) : Result {edges // Relation s q i pc edges} := do
  let bad := fun _ => s!"authored command {i} differs from instruction {pc}"
  match a : s.read i, b : q.code[pc]? with
  | some (.ret k),some (.ret j) =>
    if h : j = k then return ⟨_,.halt a (by rwa [h] at b)⟩ else throw (bad ())
  | some .fault,some .fault => return ⟨_,.fault a b⟩
  | some (.jump _),some (.jump _) => return ⟨_,.jump a b⟩
  | _,some (.jump _) => return ⟨_,.insertedJump b⟩
  | form,some (.step op l r) =>
    match form with
    | some (.step original ..) =>
      if accept : Homes.matchesOp facts original op = true ∧ policyAt s.script.frame i = policyAt q.decl pc then
        return ⟨_,.action a b (by rw [←known]; exact accept.1) accept.2⟩
    | _ => pure ()
    if aux : r = l ∧ allowed s.script i op = true ∧ Outside s.script i then
      return ⟨_,.rearrange (by rwa [aux.1] at b) aux.2⟩
    throw (bad ())
  | _,_ => throw (bad ())

private def fromTable (s : Program) (q : CheckedProc)
    (table : Option (Array (Option Homes.Facts))) (h : table = Homes.infer q)
    (pair : Nat × Nat) : Result (List (Nat × Nat)) :=
  let facts := (table.bind fun rows => rows[pair.2]?.join).getD []
  (verify s q pair.1 pair.2 facts (by unfold facts Homes.known; rw [h])).map Subtype.val

def edges (s : Program) (q : CheckedProc) := fromTable s q (Homes.infer q) rfl

/-- Compute the dataflow table once before traversing the reachable pairs. -/
@[noinline] private def traverse (s : Program) (q : CheckedProc)
    (table : Option (Array (Option Homes.Facts))) (h : table = Homes.infer q) :=
  reachableFromRoots [(0,0)] (fromTable s q table h)

abbrev Reached (s : Program) (q : CheckedProc) (i pc : Nat) :=
  Reach [(0,0)] (edges s q) (i,pc)

abbrev Positions (s : Program) (q : CheckedProc) :=
  {xs : List (Nat × Nat) // ∀ i pc, (i,pc) ∈ xs ↔ Reached s q i pc}

/-- Enumerate the physical positions of each lexical instruction in
    the alignment, including dispatch and edge-local transfers. -/
def positions (s : Program) (q : CheckedProc) : Result (Positions s q) :=
  match scan : traverse s q (Homes.infer q) rfl with
  | .error e => .error e
  | .ok all => .ok ⟨all,fun i pc => (reachableFromRoots_exact scan).2.1 (i,pc)⟩

def Valid (s : Program) (q : CheckedProc) :=
  ∀ i pc, Reached s q i pc → ∃ next, Relation s q i pc next ∧ ∀ x ∈ next, Reached s q x.1 x.2

def certify (s : Program) (q : CheckedProc) : Result (PLift (Valid s q)) :=
  match scan : traverse s q (Homes.infer q) rfl with
  | .error e => .error e
  | .ok all => .ok ⟨by
    intro i pc h
    change reachableFromRoots [(0,0)] (edges s q) = .ok all at scan
    obtain ⟨_,exactly,closed⟩ := reachableFromRoots_exact scan
    obtain ⟨ns,found,_⟩ := closed _ ((exactly _).mpr h)
    have forward : ∀ x ∈ ns, Reached s q x.1 x.2 := fun x mem => .step h found mem
    change (verify s q i pc (Homes.known q pc) rfl).map Subtype.val = .ok ns at found
    cases hit : verify s q i pc (Homes.known q pc) rfl <;> simp [hit,Except.map] at found
    rename_i v
    exact ⟨ns,found ▸ v.property,forward⟩⟩

end Vive.Compiler.Correspondence.Frame.Order
