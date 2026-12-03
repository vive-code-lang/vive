-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SourceRows.Origin
import ViveProofs.Diagnostics.Clone.Worker

/-! VC-018. Fault-producing declarations after lexical binding, generation and specialization. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open SourceRows (All)

/-- A float family can specialize call type arguments. Every other
    field, including the complete token content and source position,
    participates in the comparison of fault rows. -/
def lexical (line : Line) := {line with resolvedCall := none}

def Match (base : Proc) (line : Line) :=
  ∃ (i : Nat) (source : Line), base.body[i]? = some source ∧ lexical source = lexical line

def Preserved (base : Proc) (row : Line) := row.words = ["fault"] → Match base row

def Ordinary (row : Line) := row.words ≠ ["fault"]

/-- No explicit fault row in this body. Calls can still fault. -/
def NoFaultSite (d : Proc) := All Ordinary d.body

structure Retains (base out : Proc) : Prop where
  header : Clone.Header base out
  rows : All (Preserved base) out.body

theorem Preserved.same (found : row ∈ base.body) : Preserved base row := by
  obtain ⟨pc,here⟩ := Array.mem_iff_getElem?.mp found
  exact fun _ => ⟨pc,_,here,rfl⟩

theorem Preserved.new (ordinary : Ordinary row) : Preserved base row := fun fault => (ordinary fault).elim

theorem Retains.same (hdr : Clone.Header d p) (rows : p.body = d.body) : Retains d p :=
  ⟨hdr,fun _ hit => .same (rows ▸ hit)⟩

theorem Retains.refl (d : Proc) : Retains d d := .same ⟨rfl,rfl,rfl⟩ rfl

theorem Retains.carried (header : Clone.Header d p) (old : All (SourceRows.Source d) p.body) : Retains d p := by
  refine ⟨header,?_⟩
  intro row found fault
  obtain ⟨i,h⟩ := (old _ found).fault fault
  exact ⟨i,_,h,rfl⟩

theorem Retains.trans (first : Retains x y) (second : Retains y z) : Retains x z := by
  obtain ⟨a,b,c⟩ := first.header
  obtain ⟨u,v,w⟩ := second.header
  refine ⟨⟨u.trans a,v.trans b,w.trans c⟩,?_⟩
  intro row found fault
  obtain ⟨i,middle,hit,rel⟩ := second.rows _ found fault
  have original : middle.words = ["fault"] := (congrArg Line.words rel).trans fault
  obtain ⟨n,source,src,prior⟩ := first.rows _ (Array.mem_of_getElem? hit) original
  exact ⟨n,source,src,prior.trans rel⟩

theorem NoFaultSite.after (h : NoFaultSite a) (r : Retains a b) : NoFaultSite b := by
  intro row mem fault
  obtain ⟨i,orig,here,eq⟩ := r.rows _ mem fault
  exact h _ (Array.mem_of_getElem? here) ((congrArg Line.words eq).trans fault)

inductive Linked (srcs : List Proc) (worker : Proc) : Prop where
  | ordinary (made : NoFaultSite worker)
  | derived (parent : Proc) (member : parent ∈ srcs) (origin : Retains parent worker)

theorem Linked.original (mem : d ∈ srcs) : Linked srcs d := .derived d mem (.refl d)

theorem Linked.after (h : Linked srcs a) (r : Retains a b) : Linked srcs b := by
  cases h with
  | ordinary g => exact .ordinary (g.after r)
  | derived d mem kept => exact .derived d mem (kept.trans r)

theorem Linked.source {i : Nat} (h : Linked srcs worker) (hit : worker.body[i]? = some line)
    (fault : line.words = ["fault"]) : ∃ parent ∈ srcs, Retains parent worker ∧ Match parent line := by
  cases h with
  | ordinary made => exact (made _ (Array.mem_of_getElem? hit) fault).elim
  | derived d mem kept => exact ⟨d,mem,kept,kept.rows _ (Array.mem_of_getElem? hit) fault⟩

def Links (srcs outputs : List Proc) := ∀ d ∈ outputs, Linked srcs d

theorem Links.refl (srcs : List Proc) : Links srcs srcs := fun _ hit => .original hit

theorem Links.trans (a : Links xs ys) (b : Links ys zs) : Links xs zs := by
  intro output hit
  cases b _ hit with
  | ordinary made => exact .ordinary made
  | derived d mem kept => exact (a d mem).after kept

@[simp] theorem Links.empty : Links srcs [] := by simp [Links]

@[simp] theorem Links.cons : Links srcs (x :: xs) ↔ Linked srcs x ∧ Links srcs xs := by simp [Links]

@[simp] theorem Links.append : Links srcs (xs ++ ys) ↔ Links srcs xs ∧ Links srcs ys := by
  simp [Links,or_imp,forall_and]

/-- Adapter instructions with at least two tokens cannot be the
    single-token fault command. This checks only the row shape. -/
def multiple : List String → Bool
  | _ :: _ :: _ => true
  | _ => false

def wide (d : Proc) := d.body.toList.all fun row => multiple row.words

theorem ordinary (h : wide d) : NoFaultSite d := by
  intro row mem fault
  have long := List.all_eq_true.mp h row (by simpa using mem)
  simp [fault,multiple] at long

theorem Links.ordinary (h : outputs.all wide) : Links srcs outputs :=
  fun d mem => .ordinary (Signatures.ordinary (List.all_eq_true.mp h d mem))

theorem selected {p : Prop} [Decidable p] {yes no : Result α} (ok : (if p then yes else no) = .ok x) :
    yes = .ok x ∨ no = .ok x := by
  split at ok <;> simp [ok]

end ViveProofs.Diagnostics.Signatures
