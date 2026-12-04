-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Callee
import ViveProofs.ABI.Resources.Public

/-! The release contract for a resolved public worker callee.
The batch rule composes any supplied sequence of represented
items in the order the caller passes them. -/
namespace ViveProofs.ABI.Resources.Invocations

open Vive.C.Resources
open Vive.C.Mapped.Owners (Ledger)
open Vive.Core.Reference (Value Memory release)
open ViveProofs.ABI.Mapped.Owners (Paired)

def Implements (fn : Receiver) (rep : Payload → Value → Prop) :=
  ∀ x v l m, rep x v → Paired l m →
    fn x l = some (x.cleared,applied l x.trace) ∧ Paired (applied l x.trace) (release v m)

theorem invoked {c : Callee} {shape : Shape} (match_ : c.plan r = some shape.plan) :
    Implements (Callee.invoke c r .specified retire) (Represents shape) := by
  intro x v l m ready prior
  simp only [Callee.invoke,match_]
  exact ⟨behavior ready l,paired ready prior⟩

theorem callee {c : Callee} {shape : Shape} (rt : Vive.C.Mapped.Owners.Runtime.Checked observe header) (stores : Header.Checked header)
    (match_ : c.plan (read declarations) = some shape.plan) :
    Implements (Callee.link c declarations header observe) (Represents shape) := by
  have eq : Callee.link c declarations header observe = Callee.invoke c (read declarations) .specified retire := by
    funext x l
    simp [Callee.link,rt.read,stores.parsed,Mapped.Owners.Header.linked rt,Header.links]
  rw [eq]
  exact invoked match_

theorem direct_owner (r : Registry) : Callee.owner.plan r = some Shape.owner.plan := by
  change r.resolve r.functions.length "vv_owner" "vv_owner_drop" = some .owner
  cases r.functions.length <;> rfl

theorem direct_word (r : Registry) : Callee.word.plan r = some Shape.word.plan := rfl

def symbol {l : Vive.Core.Native.Lowering} (_d : Vive.Compiler.Rendered.Resources.Destructor r l t) :=
  Callee.mk (l.layout.ctype t) (some (l.layout.dropName t))

theorem named (d : Vive.Compiler.Rendered.Resources.Destructor r l t) :
    (symbol d).plan r = some d.checked.shape.plan := d.checked.destructor

def ordered (items : List (Payload × Value)) := items.flatMap fun x => x.1.trace

def discarded (xs : List Value) (before : Memory) := xs.foldl (fun m v => release v m) before

theorem applied_append (book : Ledger) (xs ys : Trace) :
    applied book (xs ++ ys) = applied (applied book xs) ys := by
  simp [applied,inventory_append,Vive.Core.Reference.Destruction.Inventory.followedBy,Nat.sub_sub,Array.append_assoc]

/-- The caller determines the order of the unread items. A destructor
    releases each item's children before the next call in this sequence. -/
theorem batch (run : Implements drop_ rep) (items : List (Payload × Value)) (prior : Paired before m)
    (valid : ∀ x ∈ items,rep x.1 x.2) :
    consume drop_ (items.map Prod.fst) before = some (applied before (ordered items)) ∧
    Paired (applied before (ordered items)) (discarded (items.map Prod.snd) m) := by
  induction items generalizing m before with
  | nil => simpa [consume,applied,inventory,ordered,discarded] using prior
  | cons x xs ih =>
    obtain ⟨now,more⟩ := List.forall_mem_cons.mp valid
    obtain ⟨seen,paired_⟩ := run _ _ _ _ now prior
    obtain ⟨tail,final⟩ := ih paired_ more
    have eq : consume drop_ ((x :: xs).map Prod.fst) before = consume drop_ (xs.map Prod.fst) (applied before x.1.trace) := by
      simp [consume,seen]
    have both : ordered (x :: xs) = x.1.trace ++ ordered xs := rfl
    rw [eq,both,applied_append]
    exact ⟨tail,final⟩

end ViveProofs.ABI.Resources.Invocations
