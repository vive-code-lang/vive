-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Declaration
import ViveProofs.Parser.Frames.Stream
import ViveProofs.Parser.Declarations.Operations

/-! Exact extent of a retained braced body. Reading stops after the
    matching close. The appended marker has the next token's site. -/
namespace ViveProofs.Parser.Frames
open Vive.Surface (Parse Token Cursor peek take expect syntaxError)
open Vive.Surface.Frame (bracedBody)
open Grammar.Delimiters (step)
open scoped Vive.Surface.Pass.Recursion

inductive Region : Nat → Cursor → Cursor → Prop
  | stop : Region 0 s s
  | read (positive : d > 0) (word : (token s).text ≠ "<eof>")
      (rest : Region (step d (token s).text) (advance s) t) : Region d s t

def slice (s t : Cursor) := (t.tokens.extract s.pos t.pos).push ((token t).toSite.token "<eof>")

def Body (s : Cursor) (ts : Array Token) (t : Cursor) :=
  (token s).text = "{" ∧ Region 1 (advance s) t ∧ slice s t = ts

private structure Reader (n : String) (phase : Nat → Parse (ForInStep Nat)) : Prop where
  run : bracedBody n = (do
    let s ← get
    expect "{"
    let _ ← forIn Lean.Loop.mk 1 (fun _ => phase)
    let u ← get
    let last ← peek
    return (u.tokens.extract s.pos u.pos).push (last.toSite.token "<eof>"))
  done : ∀ {d s k t}, Reads (phase d) s (.done k) t ↔ d = 0 ∧ d = k ∧ s = t
  more : ∀ {d s k t}, Reads (phase d) s (.yield k) t ↔
    d > 0 ∧ (token s).text ≠ "<eof>" ∧ step d (token s).text = k ∧ advance s = t

private theorem reader (n : String) : ∃ phase, Reader n phase := by
  refine ⟨?_,?_,?_,?_⟩
  rotate_left
  · rw [bracedBody]
    simp only [forIn_eq]
    exact rfl
  · intro d s k t
    simp [reads_ite,and_assoc,exists_and_left]
  · intro d s k t
    by_cases l : (token s).text = "{" <;> by_cases r : (token s).text = "}" <;>
      simp [reads_ite,step,l,r,and_assoc,exists_and_left]

private theorem Reader.region (reader : Reader n phase) (h : Steps (fun d => Reads (phase d)) d s k t) : Region d s t := by
  induction h with
  | done h => obtain ⟨rfl,_,rfl⟩ := reader.done.mp h; exact .stop
  | more h _ ih => obtain ⟨pos,live,rfl,rfl⟩ := reader.more.mp h; exact .read pos live ih

private theorem Reader.steps (reader : Reader n phase) (h : Region d s t) : Steps (fun d => Reads (phase d)) d s 0 t := by
  induction h with
  | stop => exact .done (reader.done.mpr ⟨rfl,rfl,rfl⟩)
  | read pos live _ ih => exact .more (reader.more.mpr ⟨pos,live,rfl,rfl⟩) ih

theorem body_iff : Reads (bracedBody n) s ts t ↔ Body s ts t := by
  obtain ⟨phase,reader⟩ := reader n
  rw [reader.run]
  simp only [reads_bind,reads_pure,reads_get,reads_expect,reads_peek,forIn_iff,and_assoc,exists_and_left,exists_eq_left']
  simp
  constructor
  · rintro ⟨op,⟨k,steps⟩,eq⟩; exact ⟨op,reader.region steps,eq⟩
  · rintro ⟨op,part,rfl⟩; exact ⟨op,⟨0,reader.steps part⟩,rfl⟩

theorem Region.live (h : Region d s t) (live : Live s) : Live t := by
  induction h with
  | stop => exact live
  | read _ word _ ih => exact ih (live.take word)

theorem Region.position (h : Region d s t) : t = {s with pos := t.pos} := by
  induction h with
  | stop => rfl
  | read _ _ _ ih => exact ih

theorem Region.span (h : Region d s t) : Span s t := by
  induction h with
  | stop => exact .refl
  | read _ _ _ ih => exact Span.advance.trans ih

theorem Body.span (h : Body s ts t) : Span s t := Span.advance.trans h.2.1.span

theorem Body.live (h : Body s ts t) (live : Live s) : Live t := h.2.1.live (live.take (by simp [h.1]))

open Declarations (Limit Group level)

private theorem update : step d text = level "{" "}" text d := by
  by_cases l : text = "{" <;> by_cases r : text = "}" <;> simp_all [step,level]

private theorem Region.stopped (h : Region d s t) (zero : d = 0) : t = s := by
  subst d
  cases h with
  | stop => rfl
  | read pos => omega

private theorem closing (positive : d > 0) (zero : step d word = 0) : word = "}" := by
  unfold step at zero
  split at zero
  · omega
  · split at zero
    · rename_i same; exact beq_iff_eq.mp same
    · omega

theorem Region.limit (h : Region d s t) (live : Live s) (positive : d > 0) :
    Limit "{" "}" s.tokens s.pos d t.pos := by
  induction h with
  | stop => omega
  | @read d s t pos notEof rest ih =>
    have inside := live.inside
    have mark : s.tokens[s.pos].text = (token s).text := by simp [token,inside]
    by_cases zero : step d (token s).text = 0
    · rw [rest.stopped zero]
      exact .close inside (mark.trans (closing pos zero)) (by rwa [mark,←update])
    · have next := ih (live.take notEof) (by omega)
      refine .next inside (.inr (by rwa [mark,←update])) (by rwa [mark]) ?_
      rwa [mark,←update]

theorem Body.group (h : Body s tokens t) (live : Live s) : Group "{" "}" s t := by
  obtain ⟨open_,rest,_⟩ := h
  refine ⟨open_,t.pos,?_,rest.position.symm⟩
  have mark : s.tokens[s.pos]'live.inside = token s := by simp [token,live.inside]
  have next := rest.limit (live.take (by simp [open_])) (by decide)
  refine .next live.inside (.inl (by simp [mark,open_])) (by simp [mark,open_]) ?_
  simpa [mark,open_,level,advance] using next

theorem Body.tokens (h : Body s body t) : body = (s.tokens.extract s.pos t.pos).push ((token t).toSite.token "<eof>") :=
  h.2.2.symm.trans (by rw [slice,h.span.tokens])

theorem Body.segment (h : Body s body t) (live : Live s) : Segment s.tokens s.pos body.toList.dropLast t.pos := by
  have last := (h.live live).inside
  rw [h.span.tokens] at last
  simpa [h.tokens] using (Segment.array h.span.forward (Nat.le_of_lt last))

theorem Body.marker (h : Body s body t) : body.back? = some ((token t).toSite.token "<eof>") := by
  rw [h.tokens]
  simp

theorem Region.close (h : Region d s t) (positive : 0 < d) :
    ∃ u, (token u).text = "}" ∧ t = advance u := by
  induction h with
  | stop => omega
  | @read d s t pos _ rest ih =>
    by_cases zero : step d (token s).text = 0
    · exact ⟨s,closing pos zero,rest.stopped zero⟩
    · exact ih (by omega)

end ViveProofs.Parser.Frames
