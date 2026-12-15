-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Session
import ViveProofs.Renderer.Hosted.Adapter

/-!
# Word responses for a caller with mixed numerical slots

The actual parameter vector is obtained from a typed physical frame.
The parsed adapter captures the same inputs in declaration order.
Its copy map for the selected status publishes every required word.
This yields each live post-call cell and preserves the initial words
that the declaration promises on the selected return path.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference Native
open Native.FloatingC.Hosted (Leaf WordAdapter)
open ScalarC.Hosted (ports Port Writes produce arguments)
open Vive.C.Scalar (Store)
open Vive.C.Scalar.Foreign (Reply)
open ViveProofs.Renderer.Hosted (Incoming Outgoing port_find port_live publication captured produced_at)
open Flow (Carries)

variable {p : Checked} {u : Vive.C.TranslationUnit} {n sym : String}
variable {i : Nat} {v slot : Slot}
variable (a : WordAdapter p u n sym)

abbrev portSpec := ports a.proc.decl

theorem word_type (pos : a.proc.decl.args[i]? = some v) : v.ty = .word := by
  simpa using List.all_eq_true.mp a.direct.1 v (List.mem_of_getElem? pos)

theorem parameter_count : a.handler.params.length = a.proc.decl.args.length := by
  simpa using a.shape.2.1

theorem captured_words (h : Ready (Leaf.words a types first) args cells) :
    Incoming (portSpec a) args cells := by
  intro i port pos
  obtain ⟨arg,hit,rfl⟩ := Option.map_eq_some.mp (by simpa only [portSpec,ports,List.getElem?_map] using pos)
  have bound : i < a.handler.params.length := (parameter_count a).symm ▸ (List.getElem?_eq_some_iff.mp hit).1
  have entry := getElem?_pos a.handler.params i bound
  obtain ⟨word,stored,bits⟩ := h.aligned _ _ entry
  have ty := types _ (List.mem_of_getElem? entry)
  rw [ty] at stored
  refine ⟨word,stored,?_⟩
  intro initial
  obtain ⟨v,read,shape⟩ := h.entry.stored _ _ hit initial
  rw [word_type a hit] at shape
  cases shape
  rename_i x
  refine ⟨x,?_,read⟩
  rw [CallInventory.value_eq_join] at read
  simpa [ty,Flow.physical] using (bits _ _ (Option.join_eq_some.mp read) rfl).2

private theorem typed_words (cells : Outgoing (portSpec a) r.ok (produce (portSpec a) args r) ret) :
    Typed.Parameters p.records a.proc.decl (a.proc.decl.liveOnExit r.ok) (produce (portSpec a) args r) := by
  intro i slot pos
  have pp := port_find pos
  by_cases active : a.proc.decl.liveOnExit r.ok slot
  · obtain ⟨_,_,has⟩ := cells _ _ pp
    obtain ⟨v,_,x⟩ := has (by simpa using active)
    rw [word_type a pos,active,x]
    exact Typed.Payload.live .word
  · have off : a.proc.decl.liveOnExit r.ok slot = false := Bool.eq_false_iff.mpr active
    rw [off,produced_at pp,port_live,off,if_neg Bool.false_ne_true]
    exact Typed.Payload.vacant

private theorem installed_words (types : Native.FloatingC.Hosted.Carrier a)
    (cells : Outgoing (portSpec a) r.ok (produce (portSpec a) args r) ret) :
    Wiring.Cells a.handler.params (produce (portSpec a) args r) ret := by
  intro i param pos
  rw [types _ (List.mem_of_getElem? pos)]
  have bound := (List.getElem?_eq_some_iff.mp pos).1
  rw [a.shape.2.1] at bound
  have port := getElem?_pos (portSpec a) i bound
  obtain ⟨_,store,read⟩ := cells _ _ port
  refine ⟨_,store,?_⟩
  intro v n hit repr
  have val : (produce (portSpec a) args r)[i]! = some v := by rw [CallInventory.value_eq_join,hit]; rfl
  have active : ((portSpec a)[i]).live r.ok := by
    rw [produced_at port] at val
    split at val <;> first | assumption | contradiction
  obtain ⟨x,rfl,held⟩ := read active
  cases Option.some.inj (val.symm.trans held)
  cases Option.some.inj repr
  exact ⟨rfl,rfl⟩

private theorem old_word {args : Slots} {r : Reply} (arity : args.size = a.proc.decl.args.length)
    (pos : a.proc.decl.args[i]? = some slot) (live : slot.live) (keep : a.proc.decl.liveOnExit r.ok slot) :
    (produce (portSpec a) args r)[i]? = args[i]? := by
  have h := (List.getElem?_eq_some_iff.mp pos).1
  have one : i < (produce (portSpec a) args r).size := by simpa [produce,portSpec] using h
  have two : i < args.size := arity.symm ▸ h
  rw [getElem?_pos (produce (portSpec a) args r) i one,getElem?_pos args i two,← getElem!_pos (produce (portSpec a) args r) i one,← getElem!_pos args i two]
  rw [produced_at (port_find pos),port_live,if_pos keep,if_pos (show (Port.of a.proc.decl slot).initial from live)]

abbrev wordResult (m : Memory) (args : Slots) (r : Reply) : Effect := ⟨r.ok,produce (portSpec a) args r,m⟩

theorem published_words (h : Ready (Leaf.words a types first) args cells) (sup : Writes (portSpec a) r) :
    a.handler.finish cells r = some (a.handler.updated cells r) ∧
      Published (Leaf.words a types first) args m (wordResult a m args r) (a.handler.updated cells r) := by
  obtain ⟨done,post⟩ := publication a.shape (captured_words a h) sup
  refine ⟨done,rfl,?_,typed_words a post,installed_words a types post,?_⟩
  · exact (Renderer.Hosted.produce_size).trans a.shape.2.1.symm
  · exact fun _ _ pos live keep => old_word a h.entry.arity pos live keep

theorem word_session (h : Ready (Leaf.words a types first) args cells) :
    Session (Leaf.words a types first) env args cells m st := by
  have linked := env.includes _ _ a.registered
  have read := captured a.shape (captured_words a h)
  constructor
  · rintro out next ⟨ps,r,found,given,rfl⟩
    cases Option.some.inj (linked.symm.trans found)
    obtain ⟨end_,issued⟩ := published_words (m := m) a h (env.supplied _ _ _ _ _ _ linked given)
    rw [←env.provider a.handler] at given
    exact ⟨_,⟨_,r,read,given,rfl,end_⟩,issued⟩
  · rintro ok ret next ⟨xs,r,pass,given,rfl,written⟩
    rw [env.provider] at given
    cases Option.some.inj (read.symm.trans pass)
    obtain ⟨end_,issued⟩ := published_words (m := m) a h (env.supplied _ _ _ _ _ _ linked given)
    cases Option.some.inj (end_.symm.trans written)
    exact ⟨_,⟨_,r,linked,given,rfl⟩,rfl,issued⟩

/-- For a guarded call the C service restores the control modes on
    either exit. The reply and the other effects come from the raw host. -/
theorem guarded_words (saved : a.handler.savesControls) (ready : Ready (Leaf.words a types first) args cells)
    {st : α × σ} {raw : Vive.C.Scalar.Foreign.Host (α × σ)}
    (valid : ScalarC.Hosted.Supplies (ScalarC.Hosted.catalog p) raw) :
    (Leaf.words a types first).handler.Run (Environment.withControls numeric raw valid).toServices cells st ok ret final ↔
      ∃ reply after, raw a.handler.symbol (arguments (portSpec a) args) st reply after ∧
        ok = reply.ok ∧ ret = a.handler.updated cells reply ∧ final = (st.1,after.2) := by
  have read := captured a.shape (captured_words a ready)
  simp only [Leaf.handler, Vive.C.Floating.Hosted.Handler.Run, Vive.C.Floating.Hosted.Services.provider,
    saved, ↓reduceIte, Environment.withControls, Vive.C.Floating.Hosted.wordCall,
    Vive.C.Floating.Hosted.protectedHost]
  constructor
  · rintro ⟨xs,reply,pass,⟨after,given,back⟩,status,finish⟩
    cases Option.some.inj (read.symm.trans pass)
    exact ⟨reply,after,given,status,Option.some.inj (finish.symm.trans
      (publication a.shape (captured_words a ready) (valid _ _ _ _ _ _ a.registered given)).1),back⟩
  · rintro ⟨reply,after,given,rfl,rfl,back⟩
    exact ⟨_,reply,read,⟨after,given,back⟩,rfl,
      (publication a.shape (captured_words a ready) (valid _ _ _ _ _ _ a.registered given)).1⟩

end ViveProofs.Renderer.Floating.Hosted
