-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Core.Reference.FrameOccupancy.Layout
import Vive.Core.Reference.Primitive.Eval

/-! Paths through borrowed descriptors and through borrowed fields of aggregates. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

variable {resources : Resources}

/-- One resident in a directly held or borrowed collection. -/
def resident (storage : Value) (i : Nat) : Option Value :=
  match storage with
  | .record fields | .reference (.record fields) => fields[i]?
  | .buffer _ cells | .reference (.buffer _ cells) => cells[i]?
  | .slice cells lo hi => (cells.toSubarray lo hi)[i]?
  | .indexed _ cells | .reference (.indexed _ cells) => cells[i]?.join
  | _ => none

/-- A nonempty chain of successful field, slice and resident projections.
    Reference represents a loan by its target value. -/
inductive Projection : Value → Value → Prop where
  | place (read : readPlace #[some parent] 0 path = .ok v) : Projection parent (.reference v)
  | cell (read : resident parent index = some v) : Projection parent (.reference v)
  | kept (cursor : parent.referent = .compact cap c) (last : c.kept.back? = some v) :
      Projection parent (.reference v)
  | slice {s : Slots} {src dst : Nat} (input : s[src]! = some parent)
      (opened : runOp policy s memory (.openSlice dst src first count) = .ok out)
      (success : out.ok = true) (value : out.slots[dst]! = some (.slice xs lo hi)) :
      Projection parent (.slice xs lo hi)
  | whole {s : Slots} {src dst : Nat} (input : s[src]! = some parent)
      (issued : runOp policy s memory (.object (.reborrow dst src)) = .ok out)
      (value : out.slots[dst]! = some (.slice xs lo hi)) :
      Projection parent (.slice xs lo hi)
  | trans (outer : Projection parent mid) (inner : Projection mid child) : Projection parent child

/-- A product or variant can hold several references to the same root.
    Their paths survive moving the payload. Plain fields add no condition. -/
inductive Attached (root : Option Value) : Value → Prop where
  | projected (here : root = some x) (path : Projection x y) : Attached root y
  | records (fields : ∀ y ∈ xs, Attached root y) : Attached root (.record xs)
  | plain (other : (y matches .reference _ | .slice .. | .record _) = false) : Attached root y

def descriptor (v : Value) := v matches .reference _ | .slice ..

private theorem Projection.ends (h : Projection x y) : descriptor y = true := by
  induction h <;> first | rfl | assumption

theorem Attached.field (h : Attached x (.record ys)) (mem : y ∈ ys) : Attached x y := by
  cases h with
  | records fields => exact fields _ mem
  | plain other => contradiction
  | projected _ path => have := path.ends; contradiction

theorem Attached.path (h : Attached x y) (loan : descriptor y = true) :
    ∃ parent, x = some parent ∧ Projection parent y := by
  cases h with
  | projected here path => exact ⟨_,here,path⟩
  | records => contradiction
  | plain other => cases y <;> contradiction

/-- Skip a whole record only when its shape excludes stored loans.
    Unknown layouts retain their obligations. -/
private def independent (records : List Record) : Nat → Layout → Bool
  | _, .value | _, .reference _ | _, .slice _ => false
  | 0, .product _ | 0, .choice _ | 0, .arrayPrefix .. => false
  | n+1, .arrayPrefix _ t => independent records n (layout records t)
  | n+1, .product ts => ts.all (fun t => independent records n (layout records t))
  | n+1, .choice tags => tags.all (fun ts => independent records n (.product ts))
  | _, _ => true

def plain (records : List Record) (k : Layout) := independent records (2*records.length + 1) k

theorem Shaped.plain (typed : Shaped rs k v) (ok : plain rs k = true) : Attached base v := by
  unfold Composition.plain at ok
  generalize 2*rs.length + 1 = fuel at ok
  induction fuel generalizing k v with
  | zero => cases typed <;> first | contradiction | exact .plain rfl
  | succ n ih =>
    cases typed <;> first | contradiction | exact .plain rfl | skip
    case arrayPrefix room items =>
      exact .records (fun v hit => ih (items v hit) ok)
    case product ts vs len items =>
      apply Attached.records
      intro x mem
      obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp mem
      have pair := List.getElem_mem (l := ts.zip vs) (show i < (ts.zip vs).length by simp [len,inside])
      rw [List.getElem_zip,eq] at pair
      exact ih (items _ _ pair) (List.all_eq_true.mp ok _ (List.getElem_mem (by omega)))
    case choice tag body =>
      have h := ih body (List.all_eq_true.mp ok _ (List.mem_of_getElem? tag))
      exact .records (List.forall_mem_cons.mpr ⟨.plain rfl,fun _ m => h.field m⟩)

/-- A descriptor can be the original argument or a projection of it.
    An aggregate argument can instead supply already-formed child loans. -/
inductive Basis where
  | root (i : Nat)
  | payload (i : Nat)
  deriving Repr, DecidableEq

def Earlier (base : Option Value) (target : Value) : Prop :=
  base = some target ∨ ∃ x, base = some x ∧ Projection x target

theorem Earlier.project (earlier : Earlier origin v) (path : Projection v w) : Attached origin w := by
  rcases earlier with same | ⟨_,start,step⟩
  · exact .projected same path
  · exact .projected start (.trans step path)

def Basis.Holds (args : Slots) (base : Option Value) : Basis → Prop
  | .root i => ∀ v, args[i]! = some v → Earlier base v
  | .payload i => ∀ v, args[i]! = some v → Attached base v

def Sources (args : Slots) (base : Option Value) (facts : List Basis) :=
  ∀ b ∈ facts, Basis.Holds args base b

def Bound (args : Slots) (facts : List Basis) (value : Value) :=
  ∀ base, Sources args base facts → Attached base value

/-- An incoming aggregate with an exact anchor may already contain
    references. Name only the payloads that share this declared parent. -/
def carriers (d : Proc) (root : Nat) : List Nat :=
  match d.args[root]? with
  | none => []
  | some parent => d.args.zipIdx.filterMap fun (s,i) =>
    if s.live && (s.ty matches .named ..) && s.exactRoot? == some parent.name then some i else none

def bases (records : List Record) (d : Proc) (root : Nat) :=
  let loans := (carriers d root).filter (fun i => !plain records (layout records d.args[i]!.ty))
  Basis.root root :: loans.map Basis.payload

/-- A caller-supplied loan must already designate its declared source.
    With no incoming loan-bearing aggregate the condition is vacuous. -/
def Anchored (d : Proc) (args : Slots) (root : Nat) :=
  ∀ i ∈ carriers d root, ∀ v, args[i]! = some v → Attached args[root]! v

theorem Anchored.of_empty (noInputs : carriers d i = []) : Anchored d args i := by
  simp [Anchored,noInputs]

theorem Anchored.sources (h : Anchored d args i) : Sources args args[i]! (bases records d i) := by
  intro b hit
  rcases List.mem_cons.mp hit with rfl | stored
  · exact fun _ here => .inl here
  · obtain ⟨j,payload,rfl⟩ := List.mem_map.mp stored
    exact h j (List.mem_filter.mp payload).1

/-- Both a nested product and a call may combine several independent
    pieces of evidence. Missing evidence leaves the value shape unchanged. -/
def Basis.collect (f : α → Option (List Basis)) : List α → Option (List Basis)
  | [] => some []
  | x :: xs => do return (← f x) ++ (← Basis.collect f xs)

theorem Sources.collected {xs : List α} (accepted : Basis.collect f xs = some facts)
    (all : Sources args base facts) {x : α} (hit : x ∈ xs) :
    ∃ part, f x = some part ∧ Sources args base part := by
  induction xs generalizing facts with
  | nil => contradiction
  | cons y ys ih =>
    cases first : f y <;> cases rest : Basis.collect f ys <;>
      simp [Basis.collect,first,rest] at accepted
    subst facts
    rcases List.mem_cons.mp hit with rfl | tail
    · exact ⟨_,first,fun b h => all b (List.mem_append_left _ h)⟩
    · exact ih rest (fun b h => all b (List.mem_append_right _ h)) tail

end Vive.Core.Reference.FrameOccupancy.Composition
