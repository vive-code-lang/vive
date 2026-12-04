-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Binding.Values
import ViveProofs.CoreSyntax.Policy.Children.Lowering

/-! Every direct call in an ordinary source body has its own
    occurrence in the worker implementing that body. A call
    to another child worker carries the projected policy. -/
namespace ViveProofs.CoreSyntax.Policy.Binding
open Vive.Core ExclusiveSlices
open Transport (Direct)
open Result (bind_ok)

inductive Shift (caller : Proc) (ln : Line) : Line → Prop where
  | same : Shift caller ln ln
  | send (c : Children.Sent fetch root key caller callee ln out) : Shift caller ln out

theorem Shift.direct (h : Shift caller a b) (src : Direct a) : Direct b := by
  cases h with
  | same => exact src
  | send c => exact .call (congrArg Line.content c.issued)

theorem Shift.location (h : Shift caller a b) : b.location = a.location := by
  cases h with
  | same => rfl
  | send c => have h := congrArg Line.location c.issued; exact h

theorem shift (plain : Direct src) (read : lowerLine rs scope ids edits n caller spans src = .ok out) :
    Shift caller src out := by
  have spelling : ∃ dst args, src.words = "call" :: dst :: args := by
    cases plain with
    | text eq | call eq => rw [Line.words,eq]; exact ⟨_,_,rfl⟩
  obtain ⟨dst,args,w⟩ := spelling
  obtain ⟨_,_,_,_,_,⟨_,rfl⟩ | ⟨_,_,⟨m⟩⟩⟩ := Children.lowerLine w read
  · exact .same
  · exact .send m

private theorem keeps {f : α → Result β} {input : Array α} {out : Array β} (ok : input.mapM f = .ok out) (mem : x ∈ input) :
    ∃ y ∈ out, f x = .ok y := by
  rcases input with ⟨xs⟩
  rcases out with ⟨ys⟩
  rw [List.mapM_toArray] at ok
  cases done : xs.mapM f <;> simp [done,Functor.map,Except.map] at ok
  subst ys
  obtain ⟨y,hit,one⟩ := Result.mapM_keeps done (by simpa using mem)
  exact ⟨y,by simpa using hit,one⟩

private def Adapted (d : Proc) (rows : Array Line) :=
  ∀ l ∈ d.body, Direct l → ∃ out ∈ rows, Shift d l out

private theorem rows {d : Proc} (run : d.body.mapM (fun l =>
      (lowerLine records scope ids edits n d spans l).mapError fun e => s!"{l.location}: {e}") = .ok lines) :
    Adapted d lines := by
  intro l hit plain
  obtain ⟨_,present,one⟩ := keeps run hit
  exact ⟨_,present,shift plain (Result.of_mapError one)⟩

def Translated (src : Proc) := Stage (Shift src) src

theorem Translated.refl (src) : Translated src src := ⟨rfl,fun _ m _ => ⟨_,m,.same⟩⟩

private theorem supported {test : Bool} {f : Proc → Result Group}
    (ok : ((if test then Check.atSource loc (ValueInputs.addGenerated worker names) else pure worker) >>= f) = .ok out)
    (h : Translated src worker) : ∃ v, Translated src v ∧ f v = .ok out := by
  split at ok
  · obtain ⟨v,read,ok⟩ := bind_ok ok
    exact ⟨v,Stage.then_ h (generated (Result.of_mapError read)) (fun _ _ p q => q.direct p),ok⟩
  · exact ⟨worker,h,ok⟩

theorem group (ok : lowerProc records scope ids edits n pairs bound d = .ok out) : Translated d out.worker := by
  unfold lowerProc at ok
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩ <;> try contradiction
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩
  · obtain ⟨_,read,ok⟩ := bind_ok ok
    cases Except.ok.inj ok; exact ⟨rfl,rows read⟩
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩ <;> try contradiction
  obtain ⟨_,_,ok⟩ := bind_ok ok
  split at ok <;> try contradiction
  obtain ⟨spans,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  split at ok <;> try contradiction
  obtain ⟨ls,read,ok⟩ := bind_ok ok
  obtain ⟨v,base,ok⟩ := supported (src:=d) ok ⟨rfl,rows read⟩
  obtain ⟨ws,_,ok⟩ := bind_ok ok
  have ready : Translated d {v with childWindows := ws} := ⟨base.header,base.calls⟩
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩
  · cases Except.ok.inj ok; exact ready
  obtain ⟨_,_,ok⟩ := bind_ok ok
  rcases branch ok with ⟨_,ok⟩ | ⟨_,ok⟩ <;> cases Except.ok.inj ok <;> exact ready

def Visible (src dst : Proc) := dst.args = src.args ∨ dst.childWindows ≠ []

theorem visibility (ok : lowerProc records scope ids edits n pairs bound d = .ok out) : Visible d out.worker := by
  obtain ⟨frames,windows⟩ := Children.layout ok
  rcases frames with ⟨_,same⟩ | ⟨width,_⟩
  · exact .inl same
  · exact .inr (windows.present (by intro h; simp [h] at width))

theorem child_slots (ok : lower p hs ext pkg retain = .ok (out,ws,a,rs)) (member : d ∈ p.procs) :
    ∃ w ∈ out.procs, Translated d w ∧ Visible d w := by
  simp only [lower,pure_bind] at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := bind_ok ok
    obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨groups,run,ok⟩ := bind_ok ok
    obtain ⟨g,made,work⟩ := Result.mapM_keeps run member
    cases Except.ok.inj ok
    exact ⟨g.worker,List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,made,List.mem_cons_self⟩),group work,visibility work⟩
  · cases Except.ok.inj ok
    exact ⟨d,member,Translated.refl _,.inl rfl⟩

theorem children (ok : lower p hs ext pkg retain = .ok (out,ws,a,rs)) (member : d ∈ p.procs) :
    ∃ w ∈ out.procs, Translated d w := by
  obtain ⟨w,here,link,_⟩ := child_slots ok member
  exact ⟨w,here,link⟩

end ViveProofs.CoreSyntax.Policy.Binding
