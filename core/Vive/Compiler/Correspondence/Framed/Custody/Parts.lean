-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Custody.Flow

/-! The frontier of an opened product consists of the fields held
    in indivisible slots. A component can itself be an intact record.
    Visit every frontier path to check its route through a call. -/
namespace Vive.Compiler.Correspondence.Framed.Custody
open Core FieldLoan

def children (s : Frame.Script) (slot : Nat) : Option (List Node) := do
  let prod ← s.products.products.find? (·.parent == slot)
  return prod.fields.zipIdx.map (fun (sub,i) => ⟨i,sub⟩)

inductive Part (s : Frame.Script) : Nat → List Node → Prop
  | leaf (closed : children s slot = none) : Part s slot []
  | field (product : children s slot = some parts) (at_ : f ∈ parts) (rest : Part s f.child tail_) :
      Part s slot (f::tail_)

private def every {P : α → Prop} (f : (x : α) → Result (PLift (P x))) :
    (xs : List α) → Result (PLift (∀ x ∈ xs, P x))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let a ← f x
    let b ← every f xs
    return ⟨List.forall_mem_cons.mpr ⟨a.down,b.down⟩⟩

abbrev Covers (s : Frame.Script) (slot : Nat) (P : List Node → Prop) :=
  (∃ route, Part s slot route) ∧ ∀ route, Part s slot route → P route

private def inspect (s : Frame.Script) (n : Nat) (slot : Nat) (P : List Node → Prop)
    (test : (route : List Node) → Result (PLift (P route))) :
    Result (PLift (Covers s slot P)) :=
  match choice : children s slot with
  | none => do
    let leaf ← test []
    return ⟨⟨[],.leaf choice⟩,by
      intro path h
      cases h with
      | leaf => exact leaf.down
      | field prod _ _ => rw [choice] at prod; contradiction⟩
  | some [] => .error "empty product partition"
  | some (x::xs) =>
    match n with
    | 0 => .error "cyclic product partition"
    | k+1 => do
      let all ← every (fun node => inspect s k node.child (fun tail_ => P (node::tail_)) (fun tail_ => test (node::tail_))) (x::xs)
      return ⟨by
        obtain ⟨tail_,rest⟩ := (all.down x (.head _)).1
        exact ⟨x::tail_,.field choice (.head _) rest⟩,by
        intro path h
        cases h with
        | leaf closed => rw [choice] at closed; contradiction
        | field prod member rest =>
          cases Option.some.inj (choice.symm.trans prod)
          exact (all.down _ member).2 _ rest⟩

/-- The route extends from the written owner through its opened
    fields and then through any partition of the borrowed slot. -/
def make (p : Frame.Order.Program) (owner : Nat) (keys : List String) (path : PlacePath)
    (dst : Nat) (suffix : List Node) : Loan :=
  let parts := trail p owner keys
  ⟨⟨owner,parts ++ suffix⟩,parts.length,path,dst⟩

theorem part_make {owner : Nat} : (make p owner keys path dst suffix).part = suffix.map Node.ordinal := by
  simp [make,Loan.part,Residence.Place.tailAt]

private theorem position (hit : locate p slot keys kind = .ok (base,path)) :
    Residence.Place.storage slot (trail p slot keys) (trail p slot keys).length = base := by
  induction keys generalizing slot kind with
  | nil => cases hit; rfl
  | cons k ks ih =>
    cases at_ : child? p slot k with
    | some sub =>
      rw [locate,at_] at hit
      rw [trail,at_]
      exact ih hit
    | none =>
      rw [locate,at_] at hit
      obtain ⟨_,_,same⟩ := Result.bind_ok hit
      cases same
      rw [trail,at_]
      rfl

private theorem outer {xs : List Node} :
    Residence.Place.storage slot (xs ++ ys) xs.length = Residence.Place.storage slot xs xs.length := by
  induction xs generalizing slot with
  | nil => simp [Residence.Place.storage]
  | cons _ _ ih => exact ih

theorem holder_make (hit : locate p slot keys kind = .ok (base,path)) :
    (make p slot keys path dst suffix).holder = base := outer.trans (position hit)

abbrev All (p : Frame.Order.Program) (q : CheckedProc) (owner : Nat) (keys : List String) (base : Nat)
    (path : PlacePath) (dst : Nat) :=
  Covers p.script base fun suffix => (make p owner keys path dst suffix).Valid p.graph q

def Owned (p : Frame.Order.Program) (q : CheckedProc) (dst : Nat) (name : String) : InputAccess → Prop
  | some (.loan,ks) => ∃ root base path, Capture.operand p.script name = .ok (.reg root) ∧
      locate p root ks .loan = .ok (base,path) ∧ All p q root ks base path dst
  | _ => True

def check (p : Frame.Order.Program) (q : CheckedProc) (dst : Nat) (name : String) (access : InputAccess) :
    Result (PLift (Owned p q dst name access)) :=
  match access with
  | some (.loan,ks) =>
    match slot : Capture.operand p.script name with
    | .ok (.reg root) =>
      match typed : locate p root ks .loan with
      | .ok (base,path) => do
        let f := make p root ks path dst
        let ok ← inspect p.script p.script.products.products.length base
          (fun suffix => (f suffix).Valid p.graph q) (fun suffix => (f suffix).check p.graph q)
        return ⟨root,base,path,slot,typed,ok.down⟩
      | .error e => .error e
    | _ => .error "missing borrowed place"
  | some (.field,_) => .ok ⟨.intro⟩
  | none => .ok ⟨.intro⟩

end Vive.Compiler.Correspondence.Framed.Custody
