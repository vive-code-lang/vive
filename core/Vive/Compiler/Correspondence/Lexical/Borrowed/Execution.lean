-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Agreement

/-! Close the stateful call family by induction on actual nested calls
    and on source call-tree depth. Every satisfied request identifies
    the exact memory passed to the continuation, including on refusal. -/
namespace Vive.Compiler.Correspondence.Lexical.Borrowed
open Core Core.Reference Region.Reference

theorem Verified.produce {d : Declaration} (ok : Verified d q imp) (inputs : d.params.read xs = some (args,roots))
    (agree : Agreement imp graph policy oracle calls meaning roots)
    (src : d.body.yields args log val) (received : Region.Trace meaning before log after_) :
    ∃ slots, Activated graph policy oracle calls (start q xs d.body.result.width) before.1 before.2
      (.returned val.isSome slots) after_.1 after_.2 ∧ published d.params.length d.body.result val slots ∧ returned xs slots := by
  have given := Formals.given inputs
  obtain ⟨slots,ran,out,views⟩ := ok.sound.produce agree (ok.initial given) src received
  exact ⟨slots,ran,out,given.returned (Initial.original views)⟩

theorem Verified.observe {d : Declaration} (ok : Verified d q imp) (inputs : d.params.read xs = some (args,roots))
    (agree : Agreement imp graph policy oracle calls meaning roots)
    (ran : Activated graph policy oracle calls (start q xs d.body.result.width) m a stop final z) :
    ∃ v slots log, d.body.yields args log v ∧ Region.Trace meaning (m,a) log (final,z) ∧
      published d.params.length d.body.result v slots ∧ returned xs slots ∧ stop = .returned v.isSome slots := by
  have given := Formals.given inputs
  obtain ⟨v,slots,trace,src,rep,out,views,eq⟩ := ok.sound.observe agree (ok.initial given) ran
  exact ⟨v,slots,trace,src,rep,out,given.returned (Initial.original views),eq⟩

namespace Family.Closed
variable {b : Family} (ok : b.Closed) {oracle : Provider.Oracle σ}

private def never : Behavior := fun _ _ _ _ _ => False

include ok in
theorem correct (permit : b.program.agrees policy) : entails (actual b.graph policy oracle) b.correct := by
  let C := Nested.closed b.graph policy oracle b.correct
  have routes : Routes.Transparent b.routes b.graph policy oracle C := by
    apply Routes.transparent Nested.decompose
    intro f m a ret s z fresh call
    refine Nested.compose ?_ call
    rintro key v xs _ rfl
    apply False.elim
    apply fresh
    change v.proc.decl.name ∈ b.members.map b.symbol
    rw [Routes.memberName v.selected]
    exact List.mem_map.mpr ⟨_,v.listed,rfl⟩
  have low : b.offers C never := by intro _ _ _ _ _ _ _ h; cases h
  have step : entails (Activated b.graph policy oracle C) b.correct := by
    intro f m a stop s z ran
    rintro name v xs called rfl
    obtain ⟨⟨args,roots⟩,given⟩ := Option.isSome_iff_exists.mp called
    have agreement := ok.agree permit (d := v.defn) (ctx := roots) Nested.runs routes Nested.holds low
    obtain ⟨r,slots,trace,body,replies,out,ports,eq⟩ := v.valid.observe given agreement ran
    have incl : includes never b.program.produces := fun h => h.elim
    obtain ⟨log,same⟩ := trace_host (replies.refine (Family.estimates incl))
    have src := Program.produces_iff.mpr ⟨v.defn,args,roots,trace,v.body,given,body,log⟩
    exact ⟨r,slots,src,same,eq,out,ports⟩
  intro f m a r s z h
  exact Nested.induction step h

include ok in
theorem covers (permit : b.program.agrees policy) (n : Nat) : b.offers (actual b.graph policy oracle) (b.program.tree n) := by
  induction n with
  | zero => intro k m args mem v final h r; cases r
  | succ n ih =>
    rintro key v xs m result s state ⟨d,words,roots,log,found,given,body,responses⟩
    cases Option.some.inj (found.symm.trans v.body)
    have agree := ok.agree permit (ctx := roots) (d := v.defn) (fun h => h) Routes.actual (ok.correct permit) ih
    obtain ⟨slots,ran,out,ports⟩ := v.valid.produce given agree body
      ((supplyHost (h := state) responses).refine (fun h => Or.inl h))
    exact ⟨slots,Activated.actual (fun h => h) ran,out,ports⟩

end Family.Closed

theorem Member.forward {b : Family} (m : Member b key) (ok : b.Closed) (permit : b.program.agrees policy) (h : b.program.produces key xs mem value final) :
    m.realizes (actual b.graph policy oracle) xs (mem,state) value (final,state) := by
  obtain ⟨n,r⟩ := h; exact ok.covers permit n m r

theorem Member.backward {b : Family} (m : Member b key) (ok : b.Closed) (permit : b.program.agrees policy) (align : aligned m.proc xs)
    (ran : Provider.Execution b.graph policy oracle (m.frame xs) [] mem state stop final last) :
    m.correct xs (mem,state) stop (final,last) := ok.correct permit ran m xs (m.valid.carriers.aligned.mpr align) rfl

theorem Member.supplied {b : Family} (m : Member b key) (r : b.program.produces key xs mem value final) :
    (m.profile.params.read xs).isSome := by
  obtain ⟨_,_,_,_,fn,input,_⟩ := Program.produces_iff.mp r
  cases Option.some.inj (fn.symm.trans m.body)
  exact Option.isSome_iff_exists.mpr ⟨_,input⟩

def emits (p : Checked) (q : CheckedProc) (policy : RunPolicy) (xs : Actuals) (mem : Memory)
    (value : Option Packet) (final : Memory) :=
  aligned q xs ∧ ∃ fuel slots,
    Machine.exec p policy fuel (start q xs (resultWidth q)) [] mem = .ok (.returned value.isSome slots,final) ∧
    emitted xs.length (resultWidth q) value slots ∧ returned xs slots

theorem Member.emits_iff {b : Family} (m : Member b key) (ok : b.Closed) (permit : b.program.agrees policy) :
    b.program.produces key xs mem value final ↔ emits b.graph m.proc policy xs mem value final := by
  have width : resultWidth m.proc = m.profile.result.width := m.valid.abi.width
  have accepts : (m.profile.params.read xs).isSome ↔ aligned m.proc xs := m.valid.carriers.aligned
  have size (valid : aligned m.proc xs) : xs.length = m.profile.arity := by
    obtain ⟨⟨_,_⟩,args⟩ := Option.isSome_iff_exists.mp (accepts.mpr valid)
    exact (Formals.given args).count
  rw [emits,width]
  constructor
  · intro h
    have align := accepts.mp (m.supplied h)
    obtain ⟨slots,r,out,ports⟩ := m.forward (policy := policy) (oracle := Provider.closed) (state := ()) ok permit h
    obtain ⟨_,n,k⟩ := Provider.Execution.closed r
    rw [size align]; exact ⟨align,n,slots,k,out.1,ports⟩
  · rintro ⟨valid,n,slots,run,out,_⟩
    obtain ⟨v,slots',src,_,same,pub,_⟩ := m.backward ok permit valid
      (Provider.Execution.of_exec (oracle := Provider.closed) (host := ()) run)
    obtain ⟨flag,rfl⟩ := Machine.Stop.returned.inj same
    rw [size valid] at out
    rwa [out.unique pub.1 flag]

end Vive.Compiler.Correspondence.Lexical.Borrowed
