-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Headers
import Vive.Core.Check.Visibility
import Vive.Core.Check.ProcedureNames

/-! The lexical scope and the emitted table agree on every ordinary
    call header, including the fresh private workers of child lowering. -/
namespace Vive.Core.Check.CallTyping
open ProcedureScope Result Admission

private def generated (ds : List Proc) (gs : List ExclusiveSlices.Group) :=
  (ds.zip gs).flatMap fun (src,g) => if (ExclusiveSlices.children src).isEmpty then [] else g.members

private theorem sub (ds : List Proc) (gs : List ExclusiveSlices.Group) :
    generated ds gs ⊆ gs.flatMap ExclusiveSlices.Group.members := by
  intro f h
  obtain ⟨⟨d,g⟩,m,hit⟩ := List.mem_flatMap.mp h
  dsimp only at hit
  split at hit <;> try contradiction
  exact List.mem_flatMap.mpr ⟨g,(List.of_mem_zip m).2,hit⟩

private theorem emitted (ds : List Proc) (gs : List ExclusiveSlices.Group) (ops : List Proc) :
    ops ++ generated ds gs ⊆ ops ++ gs.flatMap ExclusiveSlices.Group.members := by
  intro f h
  exact List.mem_append.mpr ((List.mem_append.mp h).imp_right (fun m => sub ds gs m))

private theorem workers (done : lowerSlices mode p [] {} none = .ok (q,ws,a,es)) : ws ⊆ q.procs := by
  unfold lowerSlices at done
  split at done
  · cases done; simp
  simp only [ExclusiveSlices.lower,pure_bind] at done
  split at done
  · repeat' obtain ⟨_,_,done⟩ := bind_ok done
    cases done
    exact emitted _ _ _
  · cases done; simp

private abbrev Public := Std.HashMap String Proc
private def Within (scope : ProcedureScope) (m : Public) := ∀ n : String, ∀ d, m[n]? = some d → d ∈ scope.procs

private theorem installed (h : Lexical scope all) (mem : d ∈ all) : scope.installed d ∈ scope.procs := by
  rw [h.ordered]
  exact List.mem_map_of_mem mem

private theorem original (h : Lexical scope all) : Within scope scope.publics := by
  intro n d eq
  obtain ⟨mem,pub⟩ := h.exported n d eq
  rw [←h.public_eq d mem pub]
  exact installed h mem

private def insert (s : ProcedureScope) (m : Public) (d : Proc) := m.insert d.name (s.locals.getD (d.origin,d.name) d)

private theorem additions (lex : Lexical s all) (hs : (ws : List Proc) ⊆ all) (valid : Within s m) :
    Within s (ws.foldl (insert s) m) := by
  induction ws generalizing m with
  | nil => exact valid
  | cons d ds ih =>
    apply ih (fun _ t => hs (.tail _ t))
    intro n v found
    rw [insert,Std.HashMap.getElem?_insert] at found
    split at found
    · rw [Std.HashMap.getD_eq_getD_getElem?] at found
      cases found
      exact installed lex (hs (.head _))
    · exact valid _ _ found

private theorem public_calls (lex : Lexical s all) (hs : (ws : List Proc) ⊆ all) :
    Within s (callScope s {} ws a).publics := by
  have v := additions lex hs (original lex)
  simp only [callScope,List.find?_nil,Option.elim_none]
  have fold (xs : List (String × String)) (m : Public) : xs.foldl (fun names _ => names) m = m := by
    induction xs <;> simp_all
  rw [fold]
  exact v

theorem local_target (t : ScopeTrace p mode {} none unit)
    (read : unit.calls.resolve from_ name = .ok f) : f ∈ t.localScope.procs := by
  have scope : t.localScope = unit.scope := Except.ok.inj t.attach
  have hs := workers t.split
  have h := bind_lexical t.bind
  rw [t.calls,←scope] at read
  rcases (scope_lookup _).mp read with hloc | ⟨_,hpub⟩
  · apply h.resolves (origin := from_) (n := name) (kind := "callee")
    exact (scope_lookup _).mpr (.inl hloc)
  · exact public_calls h hs _ _ hpub

private theorem preserved_header (h : Preserved f q) : header q = header f := calc
  _ = header {f with callback := q.callback,byteMap := q.byteMap} := congrArg header h
  _ = _ := rfl

private theorem emitted_header (h : callBoundary q = callBoundary f) : header q = header f := by
  simp only [header,h]

theorem emitted_target {o : Admission.Origin} (made : o.Produces input mode excluded p)
    (found : Check.findProc o.source n = .ok f) :
    ∃ q, p.findProc? n = some q ∧ header f = header q.decl := by
  obtain ⟨q,read,agree⟩ := made.binds.find found
  exact ⟨q,read,(emitted_header agree).symm⟩

theorem ordinary_target {o : Admission.Origin} (made : o.Produces input mode excluded p)
    (found : o.scope.resolve origin n = .ok f) (ordinary : f.floatFamily = false) :
    ∃ q, p.findProc? f.name = some q ∧ header f = header q.decl := by
  obtain ⟨unit,hit,source,scope,_⟩ := made.bound
  rw [←scope] at found
  obtain ⟨t⟩ := scope_trace hit
  obtain ⟨d,mem,same⟩ := t.published f (local_target t found) (.inl ordinary)
  have eq := preserved_header same
  have name : d.name = f.name := by have h := congrArg Proc.name same; exact h
  have known : Check.findProc o.source f.name = .ok d := by
    simp only [Check.findProc,←source,←name,findDecl?_named (bound_unique hit) mem,Option.elim_some]
  obtain ⟨q,read,agree⟩ := emitted_target made known
  exact ⟨q,read,eq.symm.trans agree⟩

end Vive.Core.Check.CallTyping
