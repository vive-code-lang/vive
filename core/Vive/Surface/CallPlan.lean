-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import Vive.Source.Syntax
import Vive.Surface.Types

namespace Vive.Surface.CallPlan

inductive Mode where
  | inline | shared | auto
  deriving BEq, Inhabited, Repr

def Mode.parse : String → Option Mode
  | "inline" => some .inline | "shared" => some .shared | "auto" => some .auto | _ => none

def Mode.spelling : Mode → String
  | .inline => "inline" | .shared => "shared" | .auto => "auto"

/-- Use shared frames when expanding inline would clone too much code. -/
def expansions := 128
def frameSlots := 256
def instructions := 8192

abbrev Calls := Std.HashMap String (Array String)

/-- The checker records one resolved target at every expression site. The call graph
    used by type/effect admission deduplicates identical edges, while planning needs
    a count for each occurrence in the authored body. -/
def occurrences (f : CheckedFunction) : Array String :=
  match f.decl.value with
  | .function {body := .framed _ lines,..} => lines.flatMap (fun l => (Source.Targets.names l.words).toArray)
  | .function {body := .forwarding target _,..} => #[target.text]
  | _ => f.exprs.fold (init := #[]) fun a _ info =>
    match info.call with | some (.procedure n) => a.push n | _ => a

structure Reachability where
  recursive : Bool := false
  /-- Postorder makes a child's count available to every parent in a DAG. -/
  order : Array String := #[]
  counts : Std.HashMap String Nat := {}
  uses : Std.HashMap String Nat := {}
  deriving Inhabited

namespace Traversal

abbrev cap := expansions + 1

/-- A cursor consumes occurrences in reverse source order. A suspended
    parent receives its callee's full estimate when that cursor returns. -/
structure Cursor where
  name : String
  children : Array String
  pos : Nat
  total : Nat

def Cursor.start (name : String) (children : Array String) : Cursor :=
  ⟨name,children,children.size,1⟩

@[inline] def Cursor.advance (c : Cursor) (count : Nat) := {c with pos := c.pos - 1, total := min cap (c.total + count)}

@[inline] def child (c : Cursor) := c.children[c.pos - 1]!

@[inline] def mark (s : Reachability) (n : String) := {s with counts := s.counts.insert n 0}

@[inline] def charge (s : Reachability) (n : String) :=
  {s with uses := s.uses.alter n fun count => some (count.getD 0 + 1)}

@[inline] def cycle (s : Reachability) := {s with recursive := true}

@[inline] def publish (s : Reachability) (c : Cursor) :=
  {s with counts := s.counts.insert c.name c.total, order := s.order.push c.name}

abbrev Counts := Std.HashMap String Nat

private def unseen (keys : List String) (counts : Counts) := keys.filter fun n => !counts.contains n

private theorem erase (keys : List String) (counts : Counts) (n v) :
    unseen keys (counts.insert n v) = (unseen keys counts).filter (fun k => !(n == k)) := by
  simp [unseen,List.filter_filter,Std.HashMap.contains_insert,Bool.not_or]

private theorem shrink {g : Calls} {r : Counts} (h : g[n]? = some labels) (fresh : r[n]? = none) :
    (unseen g.keys (r.insert n 0)).length < (unseen g.keys r).length := by
  have known : n ∈ g := by simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,h]
  have missing : n ∈ unseen g.keys r := by simp [unseen,Std.HashMap.mem_keys,known,Std.HashMap.contains_eq_isSome_getElem?,fresh]
  rw [erase]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨n,missing,by simp⟩

private theorem after {g : Calls} {s : Reachability} {c : Cursor} {x y : Nat} (fewer : x < y) :
    Prod.Lex (· < ·) (· < ·) ((unseen g.keys (publish s c).counts).length,x) ((unseen g.keys s.counts).length,y) := by
  have le_ : (unseen g.keys (publish s c).counts).length ≤ (unseen g.keys s.counts).length := by
    rw [publish,erase]; exact List.length_filter_le ..
  rcases Nat.lt_or_eq_of_le le_ with lt | eq
  · exact .left _ _ lt
  rw [eq]; exact .right _ fewer

private def pending : List Cursor → Nat
  | [] => 0
  | c::rest => 1 + c.pos + pending rest

/-- A zero count denotes an ancestor waiting on its children. Each
    internal occurrence charges exactly one use, including back edges. -/
def walk (g : Calls) (c : Cursor) (parents : List Cursor) (s : Reachability) : Reachability :=
  if _empty : c.pos = 0 then
    let out := publish s c
    match parents with
    | [] => out
    | p :: rest => walk g (p.advance c.total) rest out
  else
    let n := child c
    match _has : g[n]? with
    | none => walk g (c.advance 0) parents s
    | some kids =>
      let paid := charge s n
      match _hit : s.counts[n]? with
      | none => walk g (.start n kids) (c :: parents) (mark paid n)
      | some 0 => walk g (c.advance cap) parents (cycle paid)
      | some (k+1) => walk g (c.advance (k+1)) parents paid
termination_by ((unseen g.keys s.counts).length,c.pos + pending parents)
decreasing_by
  · apply after; simp only [Cursor.advance,pending]; omega
  · apply Prod.Lex.right; simp only [Cursor.advance]; omega
  · exact Prod.Lex.left _ _ (shrink _has _hit)
  · apply Prod.Lex.right; simp only [Cursor.advance]; omega
  · apply Prod.Lex.right; simp only [Cursor.advance]; omega

end Traversal

/-- Count call sites, including repeated occurrences of the same callee. Skip external
    calls. A loop body contributes once, irrespective of its runtime trip count.
    A back edge requires shared frames. Saturation propagates to the root in
    postorder, even when several paths reach the same recursive component. -/
def analyze (calls : Calls) (entry : String) :=
  Traversal.walk calls (.start entry (calls.getD entry #[])) [] (Traversal.mark {} entry)

def Reachability.foldLeaf (r : Reachability) (name : String) : Bool :=
  r.uses.getD name 0 == 1 && r.counts.getD name 0 == 1

end Vive.Surface.CallPlan
