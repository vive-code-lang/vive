-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Family

/-! Close the lexical interpretation over a family of source procedures.
    The backward proof inducts on machine calls and the forward proof
    on the source call tree. Both admit arbitrarily nested recursion. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core.Reference Region.Reference

namespace Family.Closed

variable {b : Family} (ok : b.Closed) {oracle : Provider.Oracle σ}

include ok in
private theorem backwards (runs : entails calls (actual b.graph policy oracle)) (correct : entails calls b.correct) :
    Agreement (b.imports d) b.graph policy oracle calls
      (fun e x y => b.answers d e x y ∧ Offered (b.imports d) b.graph oracle calls e x y) where
  native := fun h => by cases h
  signals := Listening.none
  exits := fun h _ => by
    obtain ⟨_,_,m,rfl⟩ := ok.imported h
    rfl
  routes := Routes.transparent_empty
  launch := fun h => by cases h
  controller := fun h => by cases h
  access := fun h => by cases h
  runs := runs
  produce := by
    intro key sig args logical xs a val z imp prepared same _ answer
    obtain ⟨_,rfl⟩ := ok.plain imp prepared
    cases same.onlyWords
    rw [callArgs_words]
    obtain ⟨s,ran,out⟩ := Offered.get imp answer.2
    obtain ⟨_,_,_,rfl⟩ := ok.imported imp
    exact ⟨s,ran,out,Borrowed.returned_words args⟩
  observe := by
    intro name sig args logical xs a stop z imported supplied_ same _ ran
    obtain ⟨arity,rfl⟩ := ok.plain imported supplied_
    cases same.onlyWords
    rw [callArgs_words] at ran
    obtain ⟨key,resolved,m,rfl⟩ := ok.imported imported
    obtain ⟨v,slots,returns,out,rfl,same⟩ := m.invoked correct arity ran
    have reply : b.answers d ⟨name,args,v⟩ a z := ⟨by rw [resolved]; exact returns,same⟩
    exact ⟨v,slots,⟨reply,m.profile,imported,slots,ran,out⟩,rfl,out,Borrowed.returned_words args⟩

include ok in
theorem correct : entails (actual b.graph policy oracle) b.correct := by
  let C : Contract σ := fun f mem a stop final z =>
    actual b.graph policy oracle f mem a stop final z ∧ b.correct f mem a stop final z
  have sound : entails C (actual b.graph policy oracle) := fun h => h.1
  have step : entails (Activated b.graph policy oracle C) C := by
    intro f mem a stop final z ran
    refine ⟨Activated.actual sound ran, ?_⟩
    rintro key v args count rfl
    obtain ⟨w,slots,trace,src,calls,out,eq⟩ :=
      v.valid.observe count (ok.backwards sound (fun h => h.2)) ran
    obtain ⟨nested,preserves⟩ := Family.answers_trace (calls.refine (fun h => h.1))
    exact ⟨w,slots,.invoke v.body count src nested,out,eq,preserves⟩
  intro f mem a stop final last run
  exact (induction_on_calls step run).2

end Family.Closed

theorem Member.backward {b : Family} (m : Member b key) (ok : b.Closed) (count : args.length = m.profile.arity)
    (run : Provider.Execution b.graph policy oracle (start m.proc args m.profile.result.width) [] mem host stop final last) :
    m.correct args (mem,host) stop (final,last) := ok.correct run m args count rfl

def Member.realizes (m : Member b key) (policy : Core.RunPolicy) (oracle : Provider.Oracle σ)
    (world : World σ) (args : List UInt64) (value : Option Packet) :=
  ∃ slots, actual b.graph policy oracle (start m.proc args m.profile.result.width) world.1 world.2
    (.returned value.isSome slots) world.1 world.2 ∧ published m.profile.arity m.profile.result value slots

private theorem supplied {m : Region.Meaning Event δ} (ok : ∀ ev ∈ log, m ev a a) :
    Region.Trace m a log a := by
  induction log with
  | nil => exact .nil
  | cons x _ ih => exact .cons (ok x (by simp)) (ih (fun e h => ok e (List.mem_cons_of_mem _ h)))

private theorem forwards {b : Family} (ok : b.Closed) (d : Definition) (log : List Event)
    (ih : ∀ e ∈ log, ∀ {key}, d.target e.request = some key → ∀ (m : Member b key) x,
      m.realizes policy oracle x e.args e.answer) :
    Agreement (b.imports d) b.graph policy oracle (actual b.graph policy oracle)
      (fun e x y => (e ∈ log ∧ x = y) ∨ Offered (b.imports d) b.graph oracle (actual b.graph policy oracle) e x y) where
  native := fun h => by cases h
  signals := Listening.none
  exits := fun h _ => by
    obtain ⟨_,_,m,rfl⟩ := ok.imported h
    rfl
  routes := Routes.transparent_empty
  launch := fun h => by cases h
  controller := fun h => by cases h
  access := fun h => by cases h
  runs := fun h => h
  produce := by
    intro n sig args logical xs a value z imp prepared same _ offer
    obtain ⟨_,rfl⟩ := ok.plain imp prepared
    cases same.onlyWords
    rw [callArgs_words]
    rcases offer with ⟨mem,rfl⟩|seen
    · obtain ⟨key,resolved,m,rfl⟩ := ok.imported imp
      obtain ⟨slots,ran,out⟩ := ih ⟨n,args,value⟩ mem resolved m a
      exact ⟨slots,.internal m.selected m.internal ran,out,Borrowed.returned_words args⟩
    · obtain ⟨s,ran,out⟩ := Offered.get imp seen
      obtain ⟨_,_,_,rfl⟩ := ok.imported imp
      exact ⟨s,ran,out,Borrowed.returned_words args⟩
  observe := by
    intro n sig args logical xs a stop z imported supplied_ same _ ran
    obtain ⟨arity,rfl⟩ := ok.plain imported supplied_
    cases same.onlyWords
    rw [callArgs_words] at ran
    obtain ⟨key,_,m,rfl⟩ := ok.imported imported
    obtain ⟨v,slots,_,out,rfl,_⟩ := m.invoked ok.correct arity ran
    exact ⟨v,slots,.inr ⟨m.profile,imported,slots,ran,out⟩,rfl,out,Borrowed.returned_words args⟩

private theorem realize {b : Family} (ok : b.Closed) (run : b.program.Answers name args value) :
    ∀ {key}, name = some key → ∀ (m : Member b key) world, m.realizes policy oracle world args value := by
  induction run with
  | invoke found count src _ ih =>
    intro key same m x
    cases Option.some.inj same
    cases Option.some.inj (found.symm.trans m.body)
    obtain ⟨slots,ran,out⟩ := m.valid.produce count (forwards ok m.defn _ ih) src
      (supplied (a := x) (fun _ h => Or.inl ⟨h,rfl⟩))
    exact ⟨slots,Activated.actual (fun h => h) ran,out⟩

theorem Member.forward {b : Family} (m : Member b key) (ok : b.Closed) (r : b.program.produces key args value) :
    m.realizes policy oracle world args value := realize ok r rfl m world

theorem Member.exec_iff {b : Family} (m : Member b key) (ok : b.Closed) (count : args.length = m.profile.arity) :
    b.program.produces key args value ↔ ∃ fuel slots,
      Machine.exec b.graph policy fuel (start m.proc args m.profile.result.width) [] mem = .ok (.returned value.isSome slots,mem) ∧
      emitted m.profile.arity m.profile.result.width value slots := by
  constructor
  · intro source
    obtain ⟨slots,run,out⟩ := m.forward (policy := policy) (oracle := Provider.closed) (world := (mem,())) ok source
    obtain ⟨_,fuel,done⟩ := Provider.Execution.closed run
    exact ⟨fuel,slots,done,out.1⟩
  · rintro ⟨k,slots,run,e⟩
    obtain ⟨v,t,source,live,eq,_⟩ := m.backward ok count
      (Provider.Execution.of_exec (oracle := Provider.closed) (host := ()) run)
    obtain ⟨flag,rfl⟩ := Machine.Stop.returned.inj eq
    rwa [e.unique live.1 flag]

end Vive.Compiler.Correspondence.Lexical
