-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Views.Edits
import ViveProofs.Renderer.Views.Group.Transition
import ViveProofs.Renderer.Views.Loans.Resumption
import ViveProofs.Renderer.Views.Operands

/-! A word loaded from an editable input must survive the root invocation.
    At a nested call we track the saved frame and all its return routes. -/
namespace ViveProofs.Renderer.Views.Captured
open Vive.C.Views Vive.Core.Native.ViewC.Edits
open Vive.C.Views.Program (Saved Resolver)
open Vive.C.Views.Loans (touched)
variable {w : Worker} {vars : Vars} {i : Nat} {s t : Slots}

private theorem placed (put : putWord vars s p x = some t) (keep : scalar? vars p ≠ some i) : t[i]? = s[i]? := by
  obtain ⟨k,v,hit,_,rfl⟩ := storedSlot put
  have apart : k ≠ i := fun same => keep (same ▸ hit)
  simp [apart]

private theorem store (put : Division.store vars s op x y dst = some t)
    (keep : dst.bind (scalar? vars) ≠ some i) : t[i]? = s[i]? := by
  cases dst
  · cases put; rfl
  obtain ⟨_,_,put⟩ := Option.bind_eq_some.mp put
  exact placed put keep

private theorem calculated {d : Calculation} (ok : plainWord (.calculation d))
    (done : d.step vars s = some (l,t)) (keep : ¬touched vars (.calculation d) i) :
    t[i]? = s[i]? := by
  cases d <;> try contradiction
  case guarded g =>
    obtain ⟨b,_,next⟩ := Option.bind_eq_some.mp done
    cases b
    · obtain ⟨v,_,out⟩ := Option.bind_eq_some.mp next
      obtain ⟨slots,put,eq⟩ := Option.bind_eq_some.mp out
      cases Option.some.inj eq
      exact placed put (by simpa [touched,Calculation.touched] using keep)
    · cases Option.some.inj next; rfl
  case division d =>
    obtain ⟨x,_,next⟩ := Option.bind_eq_some.mp done
    obtain ⟨y,_,last⟩ := Option.bind_eq_some.mp next
    simp only [touched,Calculation.touched,Bool.or_eq_true,beq_iff_eq,not_or] at keep
    cases z : d.zero <;> simp only [z] at last
    all_goals try split at last
    all_goals try {cases Option.some.inj last; rfl}
    all_goals
      obtain ⟨_,_,last⟩ := Option.bind_eq_some.mp last
      obtain ⟨u,a,end_⟩ := Option.bind_eq_some.mp last
      obtain ⟨v,b,eq⟩ := Option.bind_eq_some.mp end_
      cases Option.some.inj eq
      exact (store b keep.2).trans (store a keep.1)

private theorem member (hit : w.fetch l = some b) : (l,b) ∈ w.blocks := by
  obtain ⟨_,_,rows,_⟩ := List.lookup_eq_some_iff.mp hit
  rw [rows]; simp

private theorem quiet (a : untouched w i) (hit : w.fetch l = some b) : ¬touched w.vars b i := by
  simpa using List.all_eq_true.mp a _ (member hit)

private def simple (w : Worker) := w.blocks.all (plainWord ∘ Prod.snd)

private def Kept (i : Nat) (v : Option (Option Value)) (w : Worker) (s : Slots) : List Saved → Prop
  | [] => simple w ∧ untouched w i ∧ s[i]? = v
  | k :: rest => simple w ∧ ∀ t, Kept i v k.worker (Call.restore k.slots t k.routes) rest

private theorem Kept.simple (hold : Kept i v w s ks) : simple w := by cases ks <;> exact hold.1

private theorem Kept.change (hold : Kept i v w s ks) (eq : untouched w i → t[i]? = s[i]?) :
    Kept i v w t ks := by
  cases ks with
  | nil => exact ⟨hold.1,hold.2.1,(eq hold.2.1).trans hold.2.2⟩
  | cons => exact hold

private def Safe (i : Nat) (v : Option (Option Value)) : Program.Next → Prop
  | .undefined => True
  | .go w f ks => Kept i v w f.slots ks
  | .stop _ s _ => s[i]? = v
  | _ => False

private theorem leaving (hold : Kept i v w s ks) : Safe i v (Program.leave ok s heap ks) := by
  cases ks
  · exact hold.2.2
  · exact hold.2 s

variable {find : Resolver}
private def Resolved (find : Resolver) := ∀ name f, find name = some f → simple f.worker

private theorem resolved (valid : wordCalls texts) : Resolved (Program.resolve texts) := by
  intro name f found
  obtain ⟨row,selected,rfl⟩ := Option.map_eq_some'.mp found
  obtain ⟨at_,hit,_⟩ := (Program.index texts).selected selected
  exact List.all_eq_true.mp valid _ (List.mem_filterMap.mpr ⟨_,at_,hit⟩)

private theorem chosen (all_ : Resolved find) (got : find nm = some target)
    (pick : Program.select find target args = some w) : simple w := by
  unfold Program.select at pick
  split at pick
  · obtain ⟨test,_,next⟩ := Option.bind_eq_some.mp pick
    cases test
    · cases Option.some.inj next; exact all_ _ _ got
    obtain ⟨selected,known,rest⟩ := Option.bind_eq_some.mp next
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp rest
    cases Option.some.inj eq
    exact all_ _ _ known
  · cases Option.some.inj pick; exact all_ _ _ got

private theorem entering (all_ : Resolved find) (hold : Kept i v w s ks)
    (fetch : w.fetch l = some (.call site)) :
    Safe i v ((Program.enter find site w s heap ks).getD .undefined) := by
  cases entered : Program.enter find site w s heap ks
  · trivial
  obtain ⟨bad,_,next⟩ := Option.bind_eq_some.mp entered
  cases bad
  · obtain ⟨f,got,tail⟩ := Option.bind_eq_some.mp next
    obtain ⟨rs,placed,args⟩ := Option.bind_eq_some.mp tail
    obtain ⟨_,_,pick⟩ := Option.bind_eq_some.mp args
    obtain ⟨child,found,eq⟩ := Option.bind_eq_some.mp pick
    cases Option.some.inj eq
    exact ⟨chosen all_ got found,fun t => hold.change (fun h => Loans.unmodified placed (quiet h fetch))⟩
  · cases Option.some.inj next; exact hold

private theorem advance (all_ : Resolved find) (hold : Kept i v w s ks) :
    Safe i v (Program.advance find w ⟨l,s,heap⟩ ks) := by
  cases hit : w.fetch l with
  | none => simp [Program.advance,Program.ordinary,hit,step,Program.update,Safe]
  | some b =>
    have supported : plainWord b := List.all_eq_true.mp hold.simple _ (member hit)
    have plain : Vive.Core.Native.ViewC.Group.plain b := by
      cases b <;> first | contradiction | rfl | (rename_i d; cases d <;> first | contradiction | rfl)
    rw [Group.direct hit plain]
    cases b <;> try contradiction
    case call site => simpa [Program.ordinary,hit] using entering (heap := heap) all_ hold hit
    case calculation d =>
      simp only [Program.ordinary,hit,Program.calculate]
      cases done : d.step w.vars s
      · trivial
      rename_i pair
      obtain ⟨loc,t⟩ := pair
      exact hold.change (fun ok => calculated supported done (quiet ok hit))
    case ret ok => simpa [Program.ordinary,hit,step,Block.eval,Program.update] using leaving (ok := ok) (heap := heap) hold
    case jump => simpa [Program.ordinary,hit,step,Block.eval,Program.update,Safe] using hold
    case branch e y n =>
      cases r : test (lookup w.vars s) e <;>
        simp [Program.ordinary,hit,step,Block.eval,Program.update,r,Safe,hold]
    case assign p e loc =>
      cases r : value (lookup w.vars s) e
      · simp [Program.ordinary,hit,step,Block.eval,Program.update,r,Safe]
      rename_i x
      cases put : putWord w.vars s p x <;>
        simp [Program.ordinary,hit,step,Block.eval,Program.update,r,put,Safe]
      apply hold.change
      intro ok
      exact placed put (by simpa [touched,Block.output] using quiet ok hit)

private theorem run (all_ : Resolved find) (safe : Safe i v state)
    (done : Program.runFrom find Packed.portable n state = .returned b t heap) : t[i]? = v := by
  induction n generalizing state with
  | zero =>
    cases state <;> cases done; exact safe
  | succ n ih =>
    cases state <;> try contradiction
    case stop => cases done; exact safe
    case go w f ks =>
      obtain ⟨l,s,m⟩ := f
      exact ih (advance all_ safe) done

theorem captured (selected : Program.resolve texts symbol = some d) (valid : wordCalls texts)
    (direct : d.forward.isNone) (keep : untouched d.worker i)
    (ran : Program.invoke texts symbol fuel args heap = .returned b t final) :
    t[i]? = (Vive.C.Views.initial d.worker args heap).slots[i]? := by
  have all_ := resolved valid
  change Program.launch (Program.resolve texts) (Program.resolve texts symbol) fuel args heap = _ at ran
  simp [Program.launch,selected,Program.select,Option.isNone_iff_eq_none.mp direct] at ran
  exact run all_ (state := .go d.worker (Vive.C.Views.initial d.worker args heap) [])
    ⟨all_ _ _ selected,keep,rfl⟩ ran

end ViveProofs.Renderer.Views.Captured
