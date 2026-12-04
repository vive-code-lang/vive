-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Atomic.Client
import Vive.Core.Reference.Library.Dialogue.Completion
import Vive.Core.Reference.Library.Cancellation.Provider

/-! The concrete atomic provider operation used by each cooperative cancellation wrapper. A receipt pairs the native boolean and optional staged word with the token operation, its logical event, and the source-visible return. -/
namespace Vive.C.Sync.Cancel

open Core.Reference.Library
open Cancellation (Operation Event Response Change packed)
open Core.Reference.Machine (Stop)
open Atomic (Request Key Reply)

def request (key : Key) (alloc : Option Key) : Operation → Request
  | .create => .create 0 alloc
  | .clone => .clone key
  | .request => .store key 1
  | .requested | .check => .load key
  | .release => .release key

inductive Receipt (key : Key) : Operation → Reply → Event → Stop → Prop
  | created : Receipt key .create ⟨true,some handle⟩ (.created (some handle)) (.returned true #[packed handle])
  | refused : Receipt key .create ⟨false,none⟩ (.created none) (.returned false #[none])
  | cloned : Receipt key .clone ⟨true,none⟩ (.cloned key) (.returned true #[packed key,packed key])
  | requested : Receipt key .request ⟨true,none⟩ (.set key) (.returned true #[packed key])
  | query : Receipt key .requested ⟨true,some val⟩ (.load key val) (.returned true #[packed key,word val])
  | check : Receipt key .check ⟨true,some val⟩ (.load key val) (.returned (val == 0) #[packed key])
  | release : Receipt key .release ⟨true,none⟩ (.released key) (.returned true #[none])

theorem Receipt.response (v : Receipt k op r event stop) : Response k op event stop := by cases v <;> constructor

theorem alloc (op : Operation) : (request k id_ op).allocation id_ := by cases op <;> first | rfl | trivial

theorem receipt (ready : Atomic.Ready h (request k allocation op))
    (map : Atomic.spec (Atomic.registry h) (request k allocation op) = some (next,v)) :
    ∃ event stop, Receipt k op v event stop ∧ Change (Atomic.registry h) event next := by
  cases op <;> simp only [request] at ready map
  case create =>
    cases ready with
    | declined => cases map; exact ⟨_,_,.refused,.refused⟩
    | create free _ => cases map; exact ⟨_,_,.created,.created (by simp [Atomic.registry,free])⟩
  all_goals
    simp only [Atomic.spec] at map
    obtain ⟨old,hit,eq⟩ := Option.bind_eq_some.mp map
    cases eq
  case clone => exact ⟨_,_,.cloned,.cloned hit⟩
  case request => exact ⟨_,_,.requested,.set hit⟩
  case requested => exact ⟨_,_,.query,.load hit⟩
  case check => exact ⟨_,_,.check,.load hit⟩
  case release => exact ⟨_,_,.release,.released hit⟩

theorem bound {op : Operation} (ok : op.checked p q) :
    ∃ d : Core.Proc, d.nativeLeaf = some (.external (request k allocation op).op.symbol) := by
  have issued := ok.2
  cases op
  all_goals
    obtain ⟨sym,name,callee,eq,_,native,_⟩ := Dialogue.Declared.found issued.1
    cases eq
    exact ⟨callee.decl,native⟩

end Vive.C.Sync.Cancel
