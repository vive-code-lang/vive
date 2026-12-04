-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Storage
import Vive.C.Scalar.Header.Tokens

/-! The native storage descriptor layouts and the parsed free helpers.
A release hook receives the original allocation pointer. The
descriptor resets retain both compact cursor indices. -/
namespace Vive.C.Resources.Header

open Scalar (Tokens Lexer.tokenize)
open Scalar.Header (functionTokens consume)

def signature : Kind → List String
  | .buffer => ["typedef struct vv_buffer {","void *data;","size_t len, cap;","} vv_buffer;"]
  | .slots => ["typedef struct vv_slots {","void *data;","unsigned char *used;","size_t len, cap;","} vv_slots;"]
  | .compact => ["typedef struct {","vv_buffer storage;","size_t kept;","size_t read;","} vv_compact;"]

/-- Compare the target layout fields in declaration order, ignoring indentation. -/
def defined (header : String) (kind : Kind) :=
  List.IsInfix (signature kind) ((header.splitOn "\n").map String.trim)

private def search (part : List String) : List String → Bool
  | [] => false
  | x :: xs => (x :: xs).take part.length == part || search part xs

private theorem present (part : List String) (xs : List String) (h : search part xs) : part <:+: xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [search,Bool.or_eq_true,beq_iff_eq] at h
    cases h with
    | inl hit =>
      refine ⟨[],(x :: xs).drop part.length,?_⟩
      simpa only [hit,List.nil_append] using List.take_append_drop part.length (x :: xs)
    | inr tail =>
      obtain ⟨a,b,rfl⟩ := ih tail
      exact ⟨x :: a,b,rfl⟩

private def found (header : String) (k : Kind) := search (signature k) ((header.splitOn "\n").map String.trim)

def layout? (header : String) (fields : List String) :
    Option (PLift (fields <:+: (header.splitOn "\n").map String.trim)) :=
  let lines := (header.splitOn "\n").map String.trim
  if h : search fields lines then some ⟨present fields lines h⟩ else none

inductive Op where
  | free
  | data
  | used
  | counts
  deriving DecidableEq,Repr

def Op.next (s : Storage) (space : Option Allocation) : Op → Option (Storage × Option Allocation)
  | .free => if space.isNone then some (s,some s.allocation) else none
  | .data => some ({s with pointer := none},space)
  | .used => match s.phase with
    | .slots .. => some ({s with phase := .slots none []},space)
    | _ => none
  | .counts => some ({s with len := 0,capacity := 0},space)

def execute (ops : List Op) (s : Storage) : Option (Storage × Allocation) := do
  let (out,space) ← ops.foldlM (fun (v,a) i => i.next v a) (s,none)
  return (out,← space)

private def statement (var : String) (tokens : Tokens) : Option (Op × Tokens) := do
  for (op,pattern) in [
      (Op.free,"VV_FREE(" ++ var ++ "->data);"),
      (Op.data,var ++ "->data = NULL;"),
      (Op.used,var ++ "->used = NULL;"),
      (Op.counts,var ++ "->len = " ++ var ++ "->cap = 0;")] do
    if let some ts := consume pattern tokens then return (op,ts)
  none

def actions (name : String) : Nat → Tokens → Option (List Op)
  | _, [.symbol "}"] => some []
  | n+1, ts => do
    let (op,rest) ← statement name ts
    return op :: (← actions name n rest)
  | 0,_ => none

def helper (header name param : String) : Option (List Op) := do
  let tokens ← functionTokens header (name ++ "_free") (name ++ " *" ++ param) "void"
  actions param tokens.length tokens

structure Library where
  buffer : List Op
  slots : List Op
  deriving DecidableEq,Repr

def read (header : String) : Option Library := do
  let vec ← helper header "vv_buffer" "buf"
  let slots ← helper header "vv_slots" "s"
  return ⟨vec,slots⟩

def Library.link (lib : Library) : Retire := fun s =>
  execute (if s.kind = .slots then lib.slots else lib.buffer) s

def Library.expected : Library := ⟨[.free,.data,.counts],[.free,.data,.used,.counts]⟩

structure Checked (header : String) : Type where
  parsed : read header = some .expected
  layout : ∀ k, defined header k

def inspect? (header : String) : Option (Checked header) :=
  if h : read header = some .expected ∧ found header .buffer ∧ found header .slots ∧ found header .compact then
    some ⟨h.1,fun k => present _ _ (by
      change found header k = true
      cases k with
      | buffer => exact h.2.1
      | slots => exact h.2.2.1
      | compact => exact h.2.2.2)⟩
  else none

theorem links : Library.expected.link = retire := by
  funext s
  cases s with
  | mk ptr cap len phase => cases phase <;> rfl

theorem Checked.linked (rt : Checked header) : (read header).map Library.link = some retire := by
  simp [rt.parsed,links]

end Vive.C.Resources.Header
