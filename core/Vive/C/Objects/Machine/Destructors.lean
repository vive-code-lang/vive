-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.References
import Vive.C.Objects.Machine.State
import Vive.C.Destructors

namespace Vive.C.Objects.Machine
namespace Cleanup
open Scalar (Place Tokens)
open Declarations (Registry)
abbrev Key := String × String

structure Definition where
  key : Key
  calls : List Key
  deriving Repr, DecidableEq

private def member (reg : Registry) (ty name : String) : Option String := do
  let .record _ fields := (← Declarations.lookup reg ty).form | none
  let (f,_) ← fields.zipIdx.find? fun (f,k) => f.hasName k name
  return f.type_

def typeAt (reg : Registry) (vs : Vars) : Place → Option String
  | .field p id => (typeAt reg vs p).bind (member reg · id)
  | p => kind vs p

private def resolved (reg : Registry) (vs : Vars) (call : Destructors.Call) : Option Key := do
  guard call.arg.pointer
  return (call.target,← typeAt reg vs call.arg.place)

private def action (reg : Registry) (vs : Vars) (ts : Tokens) : Option (Key × Tokens) := do
  let (call,rest) ← Destructors.call ts
  return (← resolved reg vs call,rest)

def actions (reg : Registry) (vs : Vars) := Scalar.TokenReader.many (action reg vs)

def read (reg : Registry) (text : String) : Option Definition := do
  let d ← Destructors.read text
  let ops ← d.body.mapM (resolved reg [⟨d.pointee,d.parameter,true,false⟩])
  return ⟨(d.name,d.pointee),ops⟩

private def candidate (lines : List String) : Option (List String) := do
  guard (lines.head?.any (·.trim.startsWith "static inline void "))
  let body := lines.takeWhile (·.trim != "}")
  guard (body.length < lines.length)
  return lines.take (body.length+1)

private def collect (reg : Registry) (lines : List String) (depth : Nat) : List Definition :=
  match lines with
  | [] => []
  | x::xs =>
    let item := if depth = 0 then (candidate lines).bind fun part => read reg (String.intercalate "\n" part) else none
    item.toList ++ collect reg xs (Declarations.level x depth)

def readHeader (reg : Registry) (lines : List String) := collect reg lines 0

def parse (reg : Registry) (headers : List String) := headers.flatMap fun header => readHeader reg (header.splitOn "\n")

private def Written (reg : Registry) (d : Definition) (xs : List String) (depth : Nat) :=
  ∃ before body after_, before ++ body ++ after_ = xs ∧ before.foldl (fun n line => Declarations.level line n) depth = 0 ∧
    read reg (String.intercalate "\n" body) = some d

private theorem prefix_ (ok : candidate lines = some body) : body <+: lines := by
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp tail
  cases Option.some.inj eq
  exact List.take_prefix _ _

private theorem written (depth) (found : d ∈ collect reg xs depth) : Written reg d xs depth := by
  induction xs generalizing depth with
  | nil => cases found
  | cons x xs ih =>
    rw [collect] at found
    rcases List.mem_append.mp found with first|tail
    · split at first
      · rename_i zero
        obtain ⟨body,take_,read_⟩ := Option.bind_eq_some.mp (Option.mem_toList.mp first)
        obtain ⟨rest,eq⟩ := prefix_ take_
        exact ⟨[],body,rest,eq,zero,read_⟩
      · contradiction
    · obtain ⟨before,body,after_,eq,zero,read_⟩ := ih _ tail
      exact ⟨x::before,body,after_,congrArg (x::·) eq,zero,read_⟩

/-- The helper consists of consecutive original header lines at
    preprocessor depth zero. -/
theorem issued (member : d ∈ parse reg decls) :
    ∃ text ∈ decls, ∃ before body after_, before ++ body ++ after_ = text.splitOn "\n" ∧
      before.foldl (fun n line => Declarations.level line n) 0 = 0 ∧ read reg (String.intercalate "\n" body) = some d := by
  obtain ⟨s,hit,decl⟩ := List.mem_flatMap.mp member
  exact ⟨s,hit,written 0 decl⟩

/-- Only calls to independently parsed, terminating definitions
    taking the correct pointee type. The leaves have empty bodies. -/
inductive Inert (ds : List Definition) : Nat → Key → Prop where
  | body (found : ds.find? (·.key == k) = some d) (children : ∀ x ∈ d.calls, Inert ds n x) : Inert ds (n+1) k

private def all (check : (x : Key) → Option (PLift (Inert ds n x))) :
    (ks : List Key) → Option (PLift (∀ x ∈ ks, Inert ds n x))
  | [] => some ⟨by simp⟩
  | k::ks => do
    let head ← check k
    let tail ← all check ks
    return ⟨List.forall_mem_cons.mpr ⟨head.down,tail.down⟩⟩

private def visit (ds : List Definition) : (n : Nat) → (key : Key) → Option (PLift (Inert ds n key))
  | 0,_ => none
  | fuel+1,k =>
    match hit : ds.find? (·.key == k) with
    | some d => do return ⟨.body hit (← all (visit ds fuel) d.calls).down⟩
    | none => none

def check (ds : List Definition) := all (visit ds ds.length)

def execute (ds : List Definition) : Nat → Memory → Key → Option Memory
  | 0,_,_ => none
  | fuel+1,m,k => do
    let d ← ds.find? (·.key == k)
    d.calls.foldlM (execute ds fuel) m

private theorem sequence {xs : List Key} {f : Memory → Key → Option Memory} (full : ∀ x ∈ xs, f m x = some m) : xs.foldlM f m = some m := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,full x List.mem_cons_self]
    exact ih (List.forall_mem_cons.mp full).2

theorem Inert.runs (ok : Inert ds fuel key) (m : Memory) : execute ds fuel m key = some m := by
  induction ok with
  | body found _ ih =>
    rw [execute,found]
    exact sequence ih

theorem unchanged {calls : List Key} (ok : ∀ x ∈ calls, Inert ds n x) (m : Memory) : calls.foldlM (execute ds n) m = some m :=
  sequence (fun x h => (ok x h).runs m)

end Cleanup

end Vive.C.Objects.Machine
