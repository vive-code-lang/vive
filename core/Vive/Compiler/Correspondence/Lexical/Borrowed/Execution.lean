-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Agreement

/-! Close the stateful call family by induction on actual nested calls
    and on source call-tree depth. Every satisfied request identifies
    the exact memory passed to the continuation, including on refusal. -/
namespace Vive.Compiler.Correspondence.Lexical.Borrowed
open Core Core.Reference Region.Reference

theorem Verified.produce {d : Declaration} (ok : Verified d q imp nominal encoding) (domains : admitted (d.requires nominal) xs) (inputs : d.params.read xs = some (args,roots))
    (agree : Agreement imp graph policy oracle calls meaning roots)
    (src : d.body.yields args log val) (received : Region.Trace meaning before log after_) :
    ∃ slots, Activated graph policy oracle calls (start q xs (encoding.width d.body.result)) before.1 before.2
      (.returned (encoding.flag val) slots) after_.1 after_.2 ∧ encoding.present d.params.length d.body.result val slots ∧ returned xs slots := by
  have given := Formals.given inputs
  obtain ⟨slots,ran,out,views⟩ := ok.sound.produce agree (ok.initial given domains) src received
  exact ⟨slots,ran,out,given.returned (Initial.original views)⟩

theorem Verified.observe {d : Declaration} (ok : Verified d q imp nominal encoding) (domains : admitted (d.requires nominal) xs) (inputs : d.params.read xs = some (args,roots))
    (agree : Agreement imp graph policy oracle calls meaning roots)
    (ran : Activated graph policy oracle calls (start q xs (encoding.width d.body.result)) m a stop final z) :
    ∃ v slots log, d.body.yields args log v ∧ Region.Trace meaning (m,a) log (final,z) ∧
      encoding.present d.params.length d.body.result v slots ∧ returned xs slots ∧ stop = .returned (encoding.flag v) slots := by
  have given := Formals.given inputs
  obtain ⟨v,slots,trace,src,rep,out,views,eq⟩ := ok.sound.observe agree (ok.initial given domains) ran
  exact ⟨v,slots,trace,src,rep,out,given.returned (Initial.original views),eq⟩

namespace Family.Closed
variable {b : Family enabled arbiter} (ok : b.Closed) {oracle : Provider.Oracle σ}

include ok in
theorem step {r : Behavior (World σ)} (host : b.admits oracle) (permit : b.program.agrees policy b.denials) (congr : congruent r) (offers : b.offers (b.bounded policy oracle r) r) :
    entails (Activated b.graph policy oracle (b.bounded policy oracle r)) (b.restrict ((b.model oracle).activation r)) := by
  rintro f m a stop s z ran name _ v xs called domains rfl
  obtain ⟨⟨args,roots⟩,given⟩ := Option.isSome_iff_exists.mp called
  have agreement := ok.agree (r := r) (oracle := oracle) host permit (d := v.defn) (ctx := roots) congr offers
  obtain ⟨value,slots,trace,body,replies,out,ports,eq⟩ := v.valid.observe domains given agreement ran
  exact ⟨value,slots,⟨v.defn,args,roots,trace,v.body,given,body,replies⟩,eq,out,ports⟩

include ok in
theorem bounded (host : b.admits oracle) (permit : b.program.agrees policy b.denials) (n : Nat) :
    b.offers (b.bounded policy oracle ((b.model oracle).tree n)) ((b.model oracle).tree n) := by
  induction n with
  | zero => intro k _ m args mem v final _ r; cases r
  | succ n ih =>
    rintro key plan v xs m result s domains ⟨d,words,roots,log,found,given,body,responses⟩
    cases Option.some.inj (found.symm.trans v.body)
    have agree := ok.agree (r := (b.model oracle).tree n) (oracle := oracle) host permit (ctx := roots) (d := v.defn) (Program.tree_congr (b.model oracle) n) ih
    obtain ⟨slots,ran,out,ports⟩ := v.valid.produce domains given agree body responses
    have incl : includes ((b.model oracle).tree n) ((b.model oracle).tree (n+1)) := fun h => Program.deeper (Nat.le_succ n) h
    exact ⟨slots,Nested.compose (ok.step (r := (b.model oracle).tree n) (oracle := oracle) host permit (Program.tree_congr (b.model oracle) n) ih ran) (Nested.lifts (Family.bounded_mono incl) ran),out,ports⟩

include ok in
theorem total (host : b.admits oracle) (permit : b.program.agrees policy b.denials) : b.offers (b.bounded policy oracle (b.model oracle).produces) (b.model oracle).produces := by
  rintro key _ m xs mem val out domains ⟨n,run⟩
  obtain ⟨slots,body,pub⟩ := ok.bounded (oracle := oracle) host permit n m domains run
  have sub : includes ((b.model oracle).tree n) (b.model oracle).produces := fun h => ⟨n,h⟩
  exact ⟨slots,Family.bounded_mono sub body,pub⟩

include ok in
theorem correct (host : b.admits oracle) (permit : b.program.agrees policy b.denials) : entails (actual b.graph policy oracle) (b.correct oracle) := by
  have sub : includes ((b.model oracle).activation (b.model oracle).produces) (b.model oracle).produces := fun h => Program.produces_iff.mpr h
  have progress : entails (Activated b.graph policy oracle (b.bounded policy oracle (b.model oracle).produces)) (b.correct oracle) := by
    intro f m a ret out z ran key _ member xs valid domains e
    exact Family.restrict_mono (s := (b.model oracle).produces) sub (ok.step (r := (b.model oracle).produces) (oracle := oracle) host permit (Program.congr (b.model oracle)) (ok.total host permit) ran) member xs valid domains e
  intro f m a ret out z h
  exact Nested.induction progress h

include ok in
theorem covers (host : b.admits oracle) (permit : b.program.agrees policy b.denials) (n : Nat) : b.offers (actual b.graph policy oracle) ((b.model oracle).tree n) := by
  intro key _ m xs mem v final domains r
  obtain ⟨slots,ran,out⟩ := ok.bounded (oracle := oracle) host permit n m domains r
  exact ⟨slots,Nested.runs ran,out⟩

end Family.Closed

theorem Member.host_forward {b : Family enabled arbiter} (m : Member b key plan) (ok : b.Closed) (host : b.admits oracle)
    (permit : b.program.agrees policy b.denials) (domains : m.profile.accepts xs) (h : (b.model oracle).produces key xs a value z) :
    m.realizes (actual b.graph policy oracle) xs a value z := by
  obtain ⟨n,r⟩ := h; exact ok.covers host permit n m domains r

theorem Member.host_backward {b : Family enabled arbiter} (m : Member b key plan) (ok : b.Closed) (host : b.admits oracle)
    (permit : b.program.agrees policy b.denials) (domains : m.profile.accepts xs) (align : aligned m.proc xs)
    (ran : Provider.Execution b.graph policy oracle (m.frame xs) [] mem state stop final last) :
    m.explains (b.model oracle).produces xs (mem,state) stop (final,last) :=
  ok.correct host permit ran m xs (m.valid.carriers.aligned.mpr align) domains rfl

theorem Member.given_forward {b : Family} (m : Member b key plan) (ok : b.Closed) (permit : b.program.agrees policy b.denials)
    (domains : m.profile.accepts xs) (h : b.program.produces key xs mem value final) :
    m.realizes (actual b.graph policy oracle) xs (mem,state) value (final,state) := by
  apply m.host_forward ok b.internal permit domains
  rw [Family.model,Program.produces_keep]
  exact ⟨h,rfl⟩

theorem Member.given_backward {b : Family} (m : Member b key plan) (ok : b.Closed) (permit : b.program.agrees policy b.denials)
    (domains : m.profile.accepts xs) (align : aligned m.proc xs)
    (ran : Provider.Execution b.graph policy oracle (m.frame xs) [] mem state stop final last) :
    m.correct xs (mem,state) stop (final,last) := by
  obtain ⟨v,slots,src,ret,out⟩ := m.host_backward ok b.internal permit domains align ran
  rw [Family.model,Program.produces_keep] at src
  exact ⟨v,slots,src.1,src.2,ret,out⟩

theorem Member.forward {b : Family} (m : Member b key) (ok : b.Closed) (permit : b.program.agrees policy b.denials) (h : b.program.produces key xs mem value final) :
    m.realizes (actual b.graph policy oracle) xs (mem,state) value (final,state) :=
  m.given_forward ok permit allowed h

theorem Member.backward {b : Family} (m : Member b key) (ok : b.Closed) (permit : b.program.agrees policy b.denials) (align : aligned m.proc xs)
    (ran : Provider.Execution b.graph policy oracle (m.frame xs) [] mem state stop final last) :
    m.correct xs (mem,state) stop (final,last) :=
  m.given_backward ok permit allowed align ran

theorem Member.supplied {b : Family} (m : Member b key) (r : b.program.produces key xs mem value final) :
    (m.profile.params.read xs).isSome := by
  obtain ⟨_,_,_,_,fn,input,_⟩ := Program.produces_iff.mp r
  cases Option.some.inj (fn.symm.trans m.body)
  exact Option.isSome_iff_exists.mpr ⟨_,input⟩

def emits (p : Checked) (q : CheckedProc) (policy : RunPolicy) (xs : Actuals) (mem : Memory)
    (value : Option Packet) (final : Memory) (encoding := Encoding.packet) :=
  aligned q xs ∧ ∃ fuel slots,
    Machine.exec p policy fuel (start q xs (resultWidth q)) [] mem = .ok (.returned (encoding.flag value) slots,final) ∧
    encoding.exposed xs.length (resultWidth q) value slots ∧ returned xs slots

/-- The serial Reference machine consumes the declared native replies.
    Both the memory and the host state are part of the result. -/
def executes (p : Checked) (q : CheckedProc) (policy : RunPolicy) (oracle : Provider.Oracle σ) (xs : Actuals)
    (before : World σ) (value : Option Packet) (after_ : World σ) (encoding := Encoding.packet) :=
  aligned q xs ∧ ∃ slots, Provider.Execution p policy oracle (start q xs (resultWidth q)) [] before.1 before.2
    (.returned (encoding.flag value) slots) after_.1 after_.2 ∧ encoding.exposed xs.length (resultWidth q) value slots ∧ returned xs slots

theorem closed_executes_iff {encoding : Encoding} : executes p q policy Provider.closed xs (m,()) v (s,()) encoding ↔ emits p q policy xs m v s encoding := by
  constructor
  · rintro ⟨align,slots,r,holds⟩
    obtain ⟨_,n,k⟩ := Provider.Execution.closed r
    exact ⟨align,n,slots,k,holds⟩
  · rintro ⟨align,n,slots,h,holds⟩
    exact ⟨align,slots,Provider.Execution.of_exec h,holds⟩

theorem Member.allowed_iff {b : Family enabled arbiter} (m : Member b key plan) (ok : b.Closed) (host : b.admits oracle)
    (permit : b.program.agrees policy b.denials) (domains : m.profile.accepts xs) :
    (b.model oracle).produces key xs a value z ↔ executes b.graph m.proc policy oracle xs a value z plan.encoding := by
  have width : resultWidth m.proc = m.profile.width := m.valid.abi.width
  have accepts : (m.profile.params.read xs).isSome ↔ aligned m.proc xs := m.valid.carriers.aligned
  have size (valid : aligned m.proc xs) : xs.length = m.profile.arity := by
    obtain ⟨⟨_,_⟩,args⟩ := Option.isSome_iff_exists.mp (accepts.mpr valid)
    exact (Formals.given args).count
  rw [executes,width]
  constructor
  · intro h
    obtain ⟨slots,r,out,ports⟩ := m.host_forward ok host permit domains h
    obtain ⟨_,_,_,_,fn,input,_⟩ := Program.produces_iff.mp h
    cases Option.some.inj (fn.symm.trans m.body)
    have valid := accepts.mp (Option.isSome_iff_exists.mpr ⟨_,input⟩)
    rw [size valid]; exact ⟨valid,slots,r,out.1,ports⟩
  · rintro ⟨valid,slots,run,out,_⟩
    obtain ⟨v,slots',src,same,pub,_⟩ := m.host_backward ok host permit domains valid run
    obtain ⟨flag,rfl⟩ := Machine.Stop.returned.inj same
    rw [size valid] at out
    rwa [Encoding.unique out pub.1 flag]

theorem Member.hosted_iff {b : Family enabled arbiter} (m : Member b key) (ok : b.Closed) (host : b.admits oracle)
    (permit : b.program.agrees policy b.denials) :
    (b.model oracle).produces key xs a value z ↔ executes b.graph m.proc policy oracle xs a value z :=
  m.allowed_iff ok host permit allowed

theorem Member.given_iff {b : Family} (m : Member b key plan) (ok : b.Closed)
    (permit : b.program.agrees policy b.denials) (domains : m.profile.accepts xs) :
    b.program.produces key xs mem value final ↔ emits b.graph m.proc policy xs mem value final plan.encoding := by
  rw [←closed_executes_iff,←m.allowed_iff ok b.internal permit domains,Family.model,Program.produces_keep]
  simp [keep]

theorem Member.emits_iff {b : Family} (m : Member b key) (ok : b.Closed) (permit : b.program.agrees policy b.denials) :
    b.program.produces key xs mem value final ↔ emits b.graph m.proc policy xs mem value final :=
  m.given_iff ok permit allowed

end Vive.Compiler.Correspondence.Lexical.Borrowed
