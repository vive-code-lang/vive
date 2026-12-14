-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Storage
import Vive.C.Reader
import Vive.Source.Delimited

/-! The native storage descriptor layouts and the parsed free helpers.
A release hook receives the original allocation pointer. The
descriptor resets retain both compact cursor indices. -/
namespace Vive.C.Resources.Header

open Read

def signature : Kind → List String
  | .buffer => ["typedef struct vv_buffer {","void *data;","size_t len, cap;","} vv_buffer;"]
  | .slots => ["typedef struct vv_slots {","void *data;","unsigned char *used;","size_t len, cap;","} vv_slots;"]
  | .compact => ["typedef struct {","vv_buffer storage;","size_t kept;","size_t read;","} vv_compact;"]

abbrev trimmed (header : String) := (Source.splitFields header '\n').map String.trim

/-- Compare the target layout fields in declaration order, ignoring indentation. -/
def defined (header : String) (kind : Kind) :=
  signature kind <:+: trimmed header

private def search (part : List String) : List String → Bool
  | [] => false
  | x :: xs => part.isPrefixOf (x :: xs) || search part xs

private theorem present (part : List String) (xs : List String) (h : search part xs) : part <:+: xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases Bool.or_eq_true_iff.mp h with hit | tail
    · exact (List.isPrefixOf_iff_prefix.mp hit).isInfix
    · obtain ⟨a,b,rfl⟩ := ih tail
      exact ⟨x :: a,b,rfl⟩

def layout? (header : String) (fields : List String) :
    Option (PLift (fields <:+: trimmed header)) :=
  let lines := trimmed header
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

private def statement (param : String) : Read Op := do
  let free ← accept "VV_FREE("
  equal named param
  if free then
    skip "->data);"
    return .free
  if ← accept "->data = NULL;" then return .data
  if ← accept "->used = NULL;" then return .used
  equal (after "->len =" named) param
  skip "->cap = 0;"
  return .counts

def helper (header name param : String) : Option (List Op) :=
  function header "void" (name ++ "_free") (name ++ " *" ++ param) (many (statement param))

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
  let lines := trimmed header
  let found k := search (signature k) lines
  if h : read header = some .expected ∧ found .buffer ∧ found .slots ∧ found .compact then
    some ⟨h.1,fun k => present _ _ (by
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
