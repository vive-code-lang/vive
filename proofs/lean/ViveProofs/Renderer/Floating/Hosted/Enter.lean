-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Hosted.Inspect
import ViveProofs.Renderer.Floating.Group.Physical
import ViveProofs.Renderer.Floating.Hosted.Numeric
import ViveProofs.Renderer.Floating.Hosted.Words

/-!
# Reaching a numeric handler from a typed worker

The linked call has the argument types and occupancy of the selected
leaf. Each C actual enters a parameter object with its original bits.
The physical carrier and logical frame supply one complete input tuple
and every output position is writable. The proof discharges the leaf
reader's readiness conditions at an active call site.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference
open Native.FloatingC.Hosted (Site)
open Native.FloatingC.Group (Member)
open Native.FloatingC.Flow (Request)
open Vive.C.Scalar (Store)
open Group (Here)
open Ambient
open Reference.SlotTransfer

variable {p : Checked} {u : Vive.C.TranslationUnit} {f : Member p u} {r : Request} {site : Site f r}
variable {pc : Nat} {s : Slots} {store : Store}

theorem session {a : Native.FloatingC.Hosted.Leaf p u n sym} (ready : Ready a args cells) :
    Session a env args cells m st := by
  cases a with
  | numeric c => exact numeric_session c ready
  | words c => exact word_session c ready

theorem kinds (site : Site f r) : Wiring.Kinds site.wiring := by
  obtain ⟨leaf,_⟩ := site
  intro j x slot into decl
  cases leaf with
  | numeric a =>
    obtain ⟨port,pp,role⟩ := Leaves.at_slot a decl
    have ty := Leaves.carrier_at a pp into
    rw [ty,role.kind]
    cases port <;> rfl
  | words a types =>
    rw [word_type a decl,types _ (List.mem_of_getElem? into)]
    rfl

theorem physical (site : Site f r) (fetch : f.request pc = some r) (here : Here f pc s store) : Wiring.Physical site.wiring s store :=
  ⟨Group.distinct f,here.inside,here.callSpace fetch⟩

abbrev transferred (site : Site f r) := Wiring.copied site.wiring

structure Entered (site : Site f r) (s : Slots) (store : Store) : Prop where
  passes : r.site.accepts site.leaf.handler.params f.worker.address store
  ready : Ready site.leaf (actuals s r.args) (transferred site store)

theorem enter (valid : site.Valid) (fetch : f.request pc = some r) (here : Here f pc s store) :
    Entered site s store := by
  have inputs := Group.inputs_at site.leaf.selected fetch here
  have cells := Wiring.transferred valid.1 (kinds site) inputs (physical site fetch here)
  exact ⟨⟨valid.1.1,valid.1.2.2.1.trans valid.1.2.1,Wiring.available cells⟩,inputs,cells⟩

end ViveProofs.Renderer.Floating.Hosted
