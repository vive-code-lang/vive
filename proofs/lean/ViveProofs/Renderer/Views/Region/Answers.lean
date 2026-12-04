-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Publication
import ViveProofs.Renderer.Views.Region.Ordered.Equivalent
import ViveProofs.Renderer.Hosted.Dispatch

/-!
The selected routine's source execution and C invocation give matching public operands, bytes and numerical environment. Its write effect is confined to the editable footprint of the input frame.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open Native.ViewC.Group (Member)
open Native.ViewC.Region (CheckedBody recipe)
open IEEE.Ambient (wordBits)
open C.Views.Region (Routine Completion inputs)
open Hosted (Matched)
open Interleaving (Confined)
open ViveProofs.Arithmetic.Ambient.Region (Sees visible)
variable {p : Checked} {f : Member p ds} {args : Slots} {c : C.Views.Slots}
  {env : C.Views.Ambient.Services σ} {registry : Native.ViewC.Foreign.Catalog}
  {m : Memory} {policy : RunPolicy} {r : Routine}

def Complete (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (f : Machine.Frame) (m : Memory) (st : σ) :
    Machine.Next → σ → Prop
  | .next ..,_ => False
  | .stop out mem,last => Provider.Execution p policy oracle f [] m st out mem last

structure Reply (f : Member p ds) (r : Routine) (args : Slots) (c : C.Views.Slots) (m : Memory)
    (seen : Machine.Stop) (next : Memory) (result : Completion) : Prop where
  answer : ∃ val, seen = .returned true (args.set! r.output (some val)) ∧ Holds next val (.word result.word)
  narrow : C.Views.word32 f.worker.vars r.output → result.word.toNat < 2^32
  heap : result.heap = next.regions
  edits : Confined (footprint f.worker.vars c) m next

def Reply.ofNext (f : Member p ds) (r : Routine) (args : Slots) (c : C.Views.Slots) (m : Memory) : Machine.Next → Completion → Prop
  | .next ..,_ => False
  | .stop result mem,v => Reply f r args c m (visible f.proc.decl.args.length result) mem v

abbrev Replies (f : Member p ds) (r : Routine) (registry : Native.ViewC.Foreign.Catalog) (env : C.Views.Ambient.Services σ)
    (policy : RunPolicy) (args : Slots) (c : C.Views.Slots) (big : Bool) (m : Memory) (st : σ) :=
  Matched (Complete p policy (Native.ViewC.Ambient.serve registry env) (Machine.frame f.proc args) m st)
    (r.exec ⟨some big,true⟩ (inputs c m.regions) env.numeric st) (Reply.ofNext f r args c m)

variable (original : FrameOccupancy.Composition.Inputs p.records f.proc.decl args)
  (shared : Projection.Shared f.proc.decl.args.length m (entrySlots f.proc args) c)
include original shared

private theorem reduced (t : CheckedBody f (.reduce k)) (accept : k.shape.admits (inputs c m.regions)) :
    Replies f (.reduce k) registry env policy args c big m st := by
  have equal := received_args t.body.code.aligned original shared
  have data : Inputs k.data (inputs c m.regions) (views args) m :=
    ⟨rfl,fun l hl => (descriptors t.body.code.aligned original shared (t.slots.1 l hl)).1,
      fun l hl => (descriptors t.body.code.aligned original shared (t.slots.1 l hl)).2⟩
  let oracle := Native.ViewC.Ambient.serve registry env
  have iff_ (out mem last) :
      Sees p policy oracle f.proc 0 (entrySlots f.proc args) m st out mem last ↔
        Produces k ⟨some big,true⟩ (inputs c m.regions) (views args) m env.numeric st out mem last := by
    have eq := equivalent (host := env.numeric) (oracle := oracle) (policy := policy)
      (big := big) (st := st) (out := out) (mem := mem) (last := last) t.body t.valid rfl data accept
    change Sees p policy oracle f.proc 0 (entrySlots f.proc ((recipe k.data).arguments (given args c m))) m st out mem last ↔ _ at eq
    rwa [←equal] at eq
  have matched val : Reply f (.reduce k) args c m (ViveProofs.Arithmetic.Ambient.Region.result (recipe k.data) (given args c m) val)
      m ⟨wordBits val,m.regions⟩ := by
    refine ⟨⟨_,?_,carries val⟩,fun narrow => fits_word val (t.slots.2 narrow),rfl,.refl⟩
    unfold ViveProofs.Arithmetic.Ambient.Region.result ViveProofs.Arithmetic.Ambient.Region.published
    rw [←equal]
    rfl
  constructor
  · intro next final done
    cases next with
    | next => contradiction
    | stop stop mem =>
      obtain ⟨v,computed,seen,mem_⟩ := (iff_ (visible _ stop) mem final).mp ⟨stop,done,rfl⟩
      subst mem
      refine ⟨⟨wordBits v,m.regions⟩,⟨⟨v,computed,rfl⟩,rfl⟩,?_⟩
      simp only [Reply.ofNext,seen]
      exact matched v
  · rintro ⟨val,heap⟩ final ⟨⟨v,ran,value_⟩,heap_⟩
    change val = wordBits v at value_
    change heap = m.regions at heap_
    subst val; subst heap
    obtain ⟨stop,done,seen⟩ := (iff_ _ m final).mpr ⟨v,ran,rfl,rfl⟩
    refine ⟨.stop stop m,done,?_⟩
    simp only [Reply.ofNext,seen]
    exact matched v

private theorem written (t : CheckedBody f (.rows k ending)) (accept : C.Views.Region.Ordered.accepts k ending (inputs c m.regions)) :
    Replies f (.rows k ending) registry env policy args c big m st := by
  let a := inputs c m.regions
  let row := views args
  let oracle := Native.ViewC.Ambient.serve registry env
  let recipe_ := Native.ViewC.Region.Matrix.recipe k
  have equal := received_args (Native.ViewC.Region.Ordered.common t.body).aligned original shared
  change args = recipe_.inner.arguments (Matrix.input a row m 0) at equal
  obtain ⟨source,backed⟩ := descriptors (i := 0) (Native.ViewC.Region.Ordered.common t.body).aligned original shared rfl
  obtain ⟨at_,dest,live⟩ := target_descriptor (i := 1) (Native.ViewC.Region.Ordered.common t.body).aligned original shared rfl
  have data : Matrix.Buffers a row m := ⟨rfl,source,dest,backed,live⟩
  have iff_ (out mem last) :
      Sees p policy oracle f.proc 0 (entrySlots f.proc args) m st out mem last ↔
        C.Views.Region.Ordered.perform k ending ⟨some big,true⟩ env.numeric a st mem.regions last ∧
          Confined (Interleaving.covers (row 1)) m mem ∧ out = Matrix.result k a row m := by
    have eq := Ordered.equivalent (host := env.numeric) (oracle := oracle) (policy := policy)
      (big := big) (st := st) (res := out) (out := mem) (last := last) t.valid data t.body (fun _ => rfl) accept
    change Sees p policy oracle f.proc 0 (entrySlots f.proc (recipe_.inner.arguments (Matrix.input a row m 0))) m st out mem last ↔ _ at eq
    rwa [←equal] at eq
  have matched mem (edit : Confined (Interleaving.covers (row 1)) m mem) :
      Reply f (.rows k ending) args c m (Matrix.result k a row m) mem ⟨a.values 2,mem.regions⟩ := by
    refine ⟨⟨_,?_,.word⟩,?_,rfl,edit.weaken fun r i h => ⟨1,_,t.slots.2,at_,Views.encoded dest h⟩⟩
    · change Machine.Stop.returned true ((recipe_.inner.arguments (Matrix.input a row m 0)).set! 4 _) = _
      rw [←equal]
      rfl
    · intro low
      change C.Views.word32 f.worker.vars 4 at low
      rw [t.slots.1] at low
      contradiction
  constructor
  · intro next final done
    cases next with
    | next => contradiction
    | stop stop mem =>
      obtain ⟨ran,edit,seen⟩ := (iff_ (visible _ stop) mem final).mp ⟨stop,done,rfl⟩
      refine ⟨⟨a.values 2,mem.regions⟩,⟨ran,rfl⟩,?_⟩
      simp only [Reply.ofNext,seen]
      exact matched mem edit
  · rintro ⟨v,heap⟩ final ⟨ran,value_⟩
    change v = a.values 2 at value_
    subst v
    obtain ⟨mem,eq,edit⟩ := Ordered.confined t.valid data accept ran
    change heap = mem.regions at eq
    subst heap
    obtain ⟨stop,done,seen⟩ := (iff_ _ mem final).mpr ⟨ran,edit,rfl⟩
    refine ⟨.stop stop mem,done,?_⟩
    simp only [Reply.ofNext,seen]
    exact matched mem edit

theorem replies (t : CheckedBody f r) (accept : r.admits (inputs c m.regions)) :
    Replies f r registry env policy args c big m st := by
  cases r with
  | reduce _ => exact reduced original shared t accept
  | rows _ _ => exact written original shared t accept

end ViveProofs.Renderer.Views.Region
