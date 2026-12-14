-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Banking.Source
import Vive.C.Mapped.Owners.Runtime.Parser

/-!
# The observed service's release journal

The owner header determines whether a descriptor issues a receipt.
The runtime appends it through a protected tail pointer. Collection
runs after the workers join, credits the first matching public bank
and frees each journal node.
-/
namespace Vive.C.Service.Runtime.Receipts

abbrev Tag := UInt64 × UInt64

inductive Field where
  | bank | epoch
  deriving DecidableEq, Repr

def Field.read (v : Tag) : Field → UInt64
  | .bank => v.1
  | .epoch => v.2

structure Kernel where
  storeBank : Field
  storeEpoch : Field
  findBank : Field
  credit : Field
  appendFailure : Nat
  pushFailure : Nat
  deriving DecidableEq, Repr

def Kernel.standard : Kernel := ⟨.bank,.epoch,.bank,.epoch,70,70⟩

namespace Parser
open Scalar.Header
open Read (skip after number)
open Runtime.Parser (chunk functionBody)

private def member : Read Field
  | .name "bank" :: tail => some (.bank,tail)
  | .name "epoch" :: tail => some (.epoch,tail)
  | _ => none

private def layout (ls : List String) : Option Unit := do
  complete "struct vive_node { uint64_t value; struct vive_node *tail; };" (← chunk ls "struct vive_node {")
  complete "struct receipt { uint64_t bank, epoch; struct receipt *next; };" (← chunk ls "struct receipt {")
  let before := ((ls.dropWhile (!·.startsWith "static pthread_mutex_t receipt_lock")).take 3)
  let ls ← Scalar.Lexer.tokenize (String.intercalate " " before)
  let ls ← consume "static pthread_mutex_t receipt_lock = PTHREAD_MUTEX_INITIALIZER;" ls
  complete "static struct receipt *receipts; static struct receipt **next_receipt = &receipts;" ls

private def push (ls : List String) : Option Nat :=
  functionBody ls "static void push" "struct vive_node **head, uint64_t value" do
    skip "struct vive_node *node = malloc(sizeof *node);"
    let fail ← after "if (!node) _Exit(" number
    skip "); *node = (struct vive_node){value, *head}; *head = node;"
    return fail

private def append (ls : List String) : Option (Field × Field × Nat) :=
  functionBody ls "void vv_rt_record_receipt" "uint64_t bank, uint64_t epoch" do
    skip "struct receipt *entry = malloc(sizeof *entry);"
    let fail ← after "if (!entry) _Exit(" number
    let bankField ← after "); *entry = (struct receipt){" member
    let epochField ← after "," member
    skip ",NULL}; pthread_mutex_lock(&receipt_lock);"
    skip "*next_receipt = entry; next_receipt = &entry->next;"
    skip "pthread_mutex_unlock(&receipt_lock);"
    return (bankField,epochField,fail)

private def collect (ls : List String) : Option (Field × Field) :=
  functionBody ls "void vv_rt_collect_receipts" "struct vive_row *rows, size_t count" do
    skip "while (receipts) { struct receipt *entry = receipts; receipts = entry->next;"
    skip "for (size_t i = 0; i < count; ++i) {"
    let key ← after "if (rows[i].bank == entry->" member
    let value ← after ") { push(&rows[i].receipts, entry->" member
    skip "); break; } } free(entry); } next_receipt = &receipts;"
    return (key,value)

def read (text : Banking.Source) : Option Kernel := do
  let lines ← Banking.Parser.lines text true
  layout lines
  let (bankField,epochField,fail) ← append lines
  let (key,value) ← collect lines
  return ⟨bankField,epochField,key,value,fail,← push lines⟩

end Parser

open Mapped.Owners.Runtime (Library Action)

def release := [Action.receipt,.free,.clearPointer,.clearLength]

structure Source where
  runtime : Banking.Source
  owners : String

structure Certificate (src : Source) where
  code : Kernel
  read : Parser.read src.runtime = some code
  shape : code = .standard
  library : Library
  helpers : Mapped.Owners.Runtime.Parser.library true src.owners = some library
  actions : library.release = release

def certify (src : Source) : Except String (Certificate src) :=
  match h : Parser.read src.runtime, k : Mapped.Owners.Runtime.Parser.library true src.owners with
  | none,_ => .error "unrecognized receipt allocation, append or collection"
  | _,none => .error "unrecognized owner release implementation"
  | some code,some lib =>
    if ok : code = Kernel.standard ∧ lib.release = release then .ok ⟨code,h,ok.1,lib,k,ok.2⟩
    else .error "receipt fields or release actions differ from the service contract"

def Kernel.tag (k : Kernel) (tag : Tag) := (k.storeBank.read tag,k.storeEpoch.read tag)

def Kernel.row (k : Kernel) (items : List Row) (tag : Tag) :=
  Service.credit (k.findBank.read tag) (k.credit.read tag) items

theorem Certificate.tag (c : Certificate src) : c.code.tag t = t := by rw [c.shape]; rfl
theorem Certificate.credit (c : Certificate src) (stamp : Tag) : c.code.row items stamp = Service.credit stamp.1 stamp.2 items := by
  rw [c.shape]; rfl

end Vive.C.Service.Runtime.Receipts
