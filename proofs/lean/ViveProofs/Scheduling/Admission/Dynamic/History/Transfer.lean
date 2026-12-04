-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.History.Source

namespace ViveProofs.Scheduling.Admission.Dynamic.History
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open SmallStep (Activation Code Dispatch Tick Path Finite start dispatch)
open Borrowed (Actuals)

variable {src : Borrowed.Program} {pol : RunPolicy}

variable {f : Offer σ} {g : Offer τ} {a b : Memory × σ}

private def Replayed (f : Offer σ) (g : Offer τ) (a b : Memory × σ)
    (run_ : (Memory × τ) → (Memory × τ) → Prop) :=
  ∃ log, Reads f a.2 log b.2 ∧ ∀ x z, Reads g x log z → run_ (a.1,x) (b.1,z)

private theorem emit (one : send src pol f site req args a c b) :
    Replayed f g a b (fun x z => send src pol g site req args x c z) := by
  cases req
  case launch group name =>
    obtain ⟨bit,got,restore,child⟩ := one
    refine ⟨[⟨group,name,bit⟩],⟨_,got,rfl⟩,?_⟩
    rintro x z ⟨_,choice,rfl⟩
    exact ⟨bit,choice,restore,child⟩
  all_goals exact ⟨[],one.2.symm,fun _ _ eq => ⟨one.1,eq.symm⟩⟩

private theorem single (h : Tick (send src pol f) current a next_ b) :
    Replayed f g a b (fun x z => Tick (send src pol g) current x next_ z) := by
  induction h with
  | loop => exact ⟨[],rfl,fun _ _ eq => by cases eq; exact .loop⟩
  | resume => exact ⟨[],rfl,fun _ _ eq => by cases eq; exact .resume⟩
  | request step =>
    obtain ⟨log,seen_,run⟩ := emit (g := g) step
    exact ⟨log,seen_,fun x z read => .request (run x z read)⟩
  | enter _ ih =>
    obtain ⟨log,seen_,run⟩ := ih
    exact ⟨log,seen_,fun x z read => .enter (run x z read)⟩

private theorem replay (h : Path (send src pol f) current a next_ b) :
    Replayed f g a b (fun x z => Path (send src pol g) current x next_ z) := by
  induction h with
  | refl => exact ⟨[],rfl,fun _ _ eq => by cases eq; exact .refl⟩
  | cons one _ ih =>
    obtain ⟨xs,seen_,front⟩ := single (g := g) one
    obtain ⟨ys,seen',tail⟩ := ih
    refine ⟨xs ++ ys,reads_append.mpr ⟨_,seen_,seen'⟩,?_⟩
    intro x z read
    obtain ⟨y,before,after_⟩ := reads_append.mp read
    exact .cons (front x y before) (tail y z after_)

/-- Every finite lexical prefix has a chronological list of
    named launches. Supplying those votes with a different
    admission service reaches the same lexical command. -/
theorem trace_iff :
    Path (send src pol f) c (m,x) q (n,z) ↔
      ∃ log, Reads f x log z ∧ Path (send src pol byName) c (m,log) q (n,[]) := by
  constructor
  · intro h
    obtain ⟨log,read,go⟩ := replay (g := byName) h
    exact ⟨log,read,go log [] (by simp)⟩
  · rintro ⟨log,read,h⟩
    obtain ⟨ls,names,run⟩ := replay (g := f) h
    simp only [named_iff,List.append_nil] at names
    subst ls
    exact run _ _ read

theorem runs_iff :
    Runs src pol f k xs (m,x) v (n,z) ↔ ∃ log, Reads f x log z ∧ Issued src k pol xs m log v n :=
  trace_iff

theorem produced_iff :
    (Dynamic.source src pol).produces k xs (m,bits) v (n,rest) ↔
      ∃ log, bits = pack (votes log) rest ∧ Issued src k pol xs m log v n := by
  rw [dynamic_iff,runs_iff]
  simp only [stream_iff]

theorem marked_iff :
    (Dynamic.source src pol).produces k xs (m,pack xs_ marker) v (n,marker) ↔
      ∃ log, xs_ = votes log ∧ Issued src k pol xs m log v n := by
  rw [produced_iff]
  exact exists_congr fun _ => and_congr_left fun _ => ⟨packed,fun e => congrArg (pack · marker) e⟩

end ViveProofs.Scheduling.Admission.Dynamic.History
