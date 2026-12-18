-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Staged

/-! Binding an early input or a default preserves the single physical row. -/
namespace ViveProofs.Parser.Family.Lines
open Vive.Surface
open Frame
open DeclarationFamily (Use)

private theorem bindConstant {u v : Use} (h : u.bindConstant key books path line = .ok v)
    (available : Projection.Available books) (env : Environment u.bindings) : Environment v.bindings := by
  unfold Use.bindConstant at h
  obtain ⟨ts,scan,read⟩ := Vive.Core.Result.bind_ok h
  obtain ⟨word,got,done⟩ := Vive.Core.Result.bind_ok read
  cases done
  apply env.insert key
  apply initializerSingle (Layout.Static.initializer_iff.mp got)
  · intro cs loaded
    change books.get.map _ = .ok cs at loaded
    cases old : books.get <;> rw [old] at loaded
    · cases loaded
    · cases loaded
      have original := available _ old
      exact original
  · intro t mem
    obtain ⟨raw,hit,rfl⟩ := Array.mem_map.mp mem
    have origin : raw ∈ ts.toList := by
      rw [←Array.mem_toList_iff,Array.toList_pop,List.dropLast_eq_take] at hit
      exact List.mem_of_mem_take hit
    have single : Single raw.text := by
      rcases Grammar.Lexer.lex_member scan origin with eof | token
      · rw [eof]; exact (by decide : Single "<eof>")
      · exact fun h => token.line _ h rfl
    exact single

private abbrev Inputs := MProd Use (MProd (List DeclarationFamily.DefaultInput) Substitution.Bindings)

private def Valid (s : Inputs) :=
  Environment s.fst.bindings ∧ (∀ d ∈ s.snd.fst, Single d.source) ∧ Environment s.snd.snd

private theorem fillOne {u : Use} {d : DeclarationFamily.DefaultInput} (h : Environment u.bindings) (seen : Environment visible)
    (src : Single d.source) :
    Environment (DeclarationFamily.DefaultScope.fill f ⟨u.bindings,u.keys,#[],visible⟩ d).bindings := by
  have clean := marked_single u.keys f .default src seen
  unfold DeclarationFamily.DefaultScope.fill
  generalize DeclarationFamily.markedText d.source visible u.keys f .default = r at *
  cases r
  cases d.captureIndex?
  · exact h.insert _ clean
  · exact h

private theorem fillConstants {u v : Use} (selected : u.fillConstants fs books root path line = .ok v)
    (available : Projection.Available books) (env : Environment u.bindings) (defs : Omitted u) :
    Environment v.bindings := by
  unfold Use.fillConstants at selected
  obtain ⟨r,loop,done⟩ := Vive.Core.Result.bind_ok selected
  rw [←Array.forIn_toList] at loop
  have valid : Valid r := by
    apply Vive.Core.Result.forIn_inv loop Valid
    · exact ⟨env,defs,by simp [Environment]⟩
    rintro p _ ⟨current,pending,visible⟩ step ⟨scope,sources,seen⟩ move
    dsimp only at move scope sources seen
    -- A visited formal has one value regardless of how it was supplied.
    have add (cur : Use) (xs : List DeclarationFamily.DefaultInput)
        (clean : Environment cur.bindings) (remaining : ∀ d ∈ xs, Single d.source)
        (run : (match p.input with
          | .capture .constant => do
            let next ← cur.bindConstant p.key books path line
            return (ForInStep.yield ⟨next,xs,visible.insert p.key next.bindings[p.key]!⟩ : ForInStep Inputs)
          | _ => .ok (.yield ⟨cur,xs,visible.insert p.key cur.bindings[p.key]!⟩)) = .ok step) :
        match step with | .done s | .yield s => Valid s := by
      split at run
      · obtain ⟨_,got,done⟩ := Vive.Core.Result.bind_ok run
        cases done
        have updated := bindConstant got available clean
        exact ⟨updated,remaining,seen.insert _ updated.named⟩
      · cases run
        exact ⟨clean,remaining,seen.insert _ clean.named⟩
    cases pending with
    | nil =>
      have ok := add current [] scope sources move
      cases step <;> exact ok
    | cons d tail =>
      dsimp only at move
      split at move
      · have ok := add _ tail (fillOne scope seen (sources _ List.mem_cons_self))
          (fun x h => sources x (List.mem_cons_of_mem _ h)) move
        cases step <;> exact ok
      · have ok := add current _ scope sources move
        cases step <;> exact ok
  obtain ⟨chosen,pending,visible⟩ := r
  dsimp only at done
  by_cases stm : u.family.statements = true
  all_goals simp only [stm, Bool.false_eq_true, ↓reduceIte] at done
  all_goals split at done <;> cases done <;> exact valid.1

theorem resolveInputs {u v : Use} (hit : u.resolveInputs fs books root line path = .ok v)
    (available : Projection.Available books) (env : Environment u.bindings) (defs : Omitted u) :
    Environment v.bindings := by
  unfold Use.resolveInputs at hit
  split at hit
  · exact fillConstants hit available env defs
  · cases hit; exact env

end ViveProofs.Parser.Family.Lines
