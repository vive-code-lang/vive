-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SourceRows.Dispatch
import ViveProofs.Diagnostics.SourceRows.Patterns
import ViveProofs.Diagnostics.SourceRows.Elaborate
import ViveProofs.Diagnostics.SourceRows.Refusals
import ViveProofs.Diagnostics.Bindings
import ViveProofs.Diagnostics.SliceIssues.Scan

/-! Rejections during body expansion and resolution keep the location of their original signature. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

open Admission

private theorem reflected {action : Result α} {f : α → Result β}
    (bad : action >>= f = .error msg) (ok : ∀ a, ∃ v, f a = .ok v) : action = .error msg := by
  cases action with
  | error e => cases (Except.error.inj bad); rfl
  | ok a =>
    obtain ⟨_,ready⟩ := ok a
    change f a = .error msg at bad
    rw [ready] at bad
    contradiction

private theorem step_error {xs : List α} {step : α → β → Result (ForInStep β)}
    (bad : forIn xs init step = .error msg) : ∃ x ∈ xs, ∃ v, step x v = .error msg := by
  induction xs generalizing init with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.forIn_cons] at bad
    cases hit : step x init with
    | error why =>
      have same := Except.error.inj (show (Except.error why : Result β) = .error msg by rwa [hit] at bad)
      exact ⟨x,by simp,init,by rw [hit,same]⟩
    | ok next =>
      rw [hit] at bad
      cases next with
      | done _ => contradiction
      | yield _ =>
        obtain ⟨y,mem,v,failed⟩ := ih bad
        exact ⟨y,List.mem_cons_of_mem _ mem,v,failed⟩

private theorem issue {action : Result α} (bad : problemAt site action = .error msg) :
    msg.startsWith (site ++ ":") := by
  cases action with
  | ok _ => contradiction
  | error why =>
    have text : Preparation.display site why = msg := Except.error.inj bad
    rw [←text]
    exact Preparation.retains_site ..

theorem pattern_site (bad : matchCalls records scope d = .error msg) :
    ∃ line ∈ d.body, ∃ spec args, line.words = "match call" :: spec :: args ∧ msg.startsWith (line.location ++ ":") := by
  unfold matchCalls at bad
  split at bad <;> try contradiction
  simp only [pure_bind,←Array.forIn_toList] at bad
  have walk := reflected bad (by rintro ⟨_,_,_⟩; exact ⟨_,rfl⟩)
  obtain ⟨line,mem,⟨b,results,starts⟩,err⟩ := step_error walk
  refine ⟨line,by simpa using mem,?_⟩
  dsimp only at err
  split at err <;> try contradiction
  exact ⟨_,_,by assumption,issue (reflected err (fun _ => ⟨_,rfl⟩))⟩

def Located (d : Proc) (msg : String) :=
  msg.startsWith (d.location ++ ":") ∨ ∃ (i : Nat) (row : Line), d.body[i]? = some row ∧ msg.startsWith (row.location ++ ":")

private theorem position {line : Line} {msg : String} (src : Source d line) (prefix_ : msg.startsWith (line.location ++ ":")) : Located d msg := by
  cases src with
  | header made => rw [made.location] at prefix_; exact .inl prefix_
  | body i row from_ => rw [from_.location] at prefix_; exact .inr ⟨i,_,row,prefix_⟩

theorem resolution_site {scope : Admission.CallScope} {line : Line} (sent : Check.dispatch scope d = .ok q)
    (bound : matchCalls p.records scope q = .ok (worker,names))
    (ready : Elaboration.prepare p scope methods worker names = .ok prep)
    (err : Resolution.At (resolution p scope (scope.apply prep)) pc line built why msg) : Source d line := by
  have source := ((dispatched sent).trans (matched bound)).trans (prepared ready)
  have final := (source.trans (routing scope prep)).trans (expanded _)
  exact final.rows line (Array.mem_of_getElem? err.first.found)

theorem located (bad : Bodies.Failure p scope methods d phase msg) : Located d msg := by
  cases bad with
  | dispatch err =>
    obtain ⟨i,site,why,_,read,_,_,rfl⟩ := Dispatch.reported scope d err
    exact .inr ⟨i,site,read,Preparation.prefixed ..⟩
  | patterns sent err =>
    obtain ⟨site,mem,_,_,_,here⟩ := pattern_site err
    exact position ((dispatched sent).rows site mem) here
  | operands sent bound err =>
    have keep := (dispatched sent).trans (matched bound)
    rcases err.2 with ⟨_,l,_,_,h⟩|⟨_,_,_,failed|⟨_,_,_,_,rfl⟩⟩
    · exact position (keep.rows _ (Array.mem_of_getElem? h.first.found)) h.located
    · unfold PlaceOperands.Builder.priorityPlaces at failed
      split at failed <;> try contradiction
      obtain ⟨why,_,rfl⟩ := (SliceIssues.atSource_iff _).mp failed
      rw [keep.location]
      exact .inl (Preparation.prefixed ..)
    · rw [keep.location]
      exact .inl (Preparation.prefixed ..)
  | resolve sent bound ready err =>
    have site := resolution_site sent bound ready err
    rw [err.reported]
    exact position site (Preparation.prefixed ..)

/-- Every rejection by the real resolver carries a location from the
    input declaration, across all its expansion phases. -/
theorem rejected (bad : resolveBody p scope methods d = .error msg) : Located d msg := by
  obtain ⟨_,phase,err⟩ := (Bodies.resolve_error_iff d).mp bad
  exact located err

/-- Once preceding bodies pass inspection, the first body rejection
    reaches the file loader with its full diagnostic and location. -/
theorem fromFiles (capture : files.modules = .ok modules) (decls : Vive.Frontend.declarations modules = .ok ds)
    (config : configure ds.program = .ok p) (ready : bindBodies p false {} none = .ok bound)
    (order : bound.locals = earlier ++ d :: rest)
    (prior : earlier.mapM (Cache.inspect bound {} none) = .ok results)
    (issue : resolveBody bound.source (Diagnostics.Cache.calls bound {}) bound.methods d = .error msg) :
    Located d msg ∧ Vive.Compiler.fromFiles files configure = .error msg := by
  obtain ⟨local_,phase,err⟩ := (Bodies.resolve_error_iff d).mp issue
  exact ⟨located err,Bindings.fromFiles capture decls config ready
    (Bindings.first_of_resolution order prior local_ err)⟩

end ViveProofs.Diagnostics.SourceRows
