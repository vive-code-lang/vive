-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Propagation

namespace Vive.Core.Typing

namespace Authority

/-- Compatibility of the linked protocol grants requires the exact state. -/
theorem grant_equal {a b : Standard.Ctx} : Standard.rules.fits a b ↔ a = b := by
  rcases a with ⟨⟨h,u⟩,s,t⟩
  rcases b with ⟨⟨h',u'⟩,s',t'⟩
  change (((h == h' && u == u') &&
    ((Vive.Frame.rules AtomicLibrary.rules).fits s s' &&
     (Vive.Frame.rules ProtocolLibrary.rules).fits t t')) = true) ↔ _
  cases s <;> cases s' <;> cases t <;> cases t' <;>
    simp [Vive.Frame.rules,AtomicLibrary.rules,ProtocolLibrary.rules]

private abbrev Claim := Nat × Standard.Ctx

private def Covers (q : CheckedProc) (held : Grants) (xs : List Claim) : Prop :=
  ∀ e ∈ xs, Arrives q held e.1 e.2

/-- If the local rule is satisfiable, these demands precisely characterize
    which continuation tables satisfy it. -/
private structure Demands (q : CheckedProc) (P : Grants → Prop) where
  edges : List Claim
  exact : ∀ {a b}, P a → (Covers q b edges ↔ P b)

namespace Demands

private def localCheck (P : Prop) : Demands q (fun _ => P) :=
  ⟨[], by simp [Covers]⟩

private def send (dst : Nat) (g : Standard.Ctx) : Demands q (fun h => Arrives q h dst g) :=
  ⟨[(dst,g)],by simp [Covers]⟩

private theorem both_iff : Covers q h (xs ++ ys) ↔ Covers q h xs ∧ Covers q h ys :=
  List.forall_mem_append

private def both (x : Demands q P) (y : Demands q Q) : Demands q (fun h => P h ∧ Q h) :=
  ⟨x.edges ++ y.edges,fun ⟨a,b⟩ => by rw [both_iff,x.exact a,y.exact b]⟩

private def when (p : Prop) [Decidable p] (x : Demands q P) : Demands q (fun h => p → P h) :=
  if ok : p then ⟨x.edges,fun yes => by simp [ok,x.exact (yes ok)]⟩ else ⟨[],by simp [ok,Covers]⟩

private def outcomes {P : Bool → Grants → Prop} (x : ∀ ok, Demands q (P ok)) :
    Demands q (fun h => ∀ ok, P ok h) :=
  ⟨(x false).edges ++ (x true).edges,fun yes => by
    rw [both_iff,(x false).exact (yes false),(x true).exact (yes true)]
    simp⟩

private def found {P : α → Grants → Prop} (av : Option α) (x : ∀ v, Demands q (P v)) :
    Demands q (fun h => Found av (fun v => P v h)) :=
  match av with
  | none => ⟨[],by simp [Found]⟩
  | some v => ⟨(x v).edges,by simp [Found]; exact fun ok => (x v).exact ok⟩

private def possible (k : Nat) (v : Option Standard.Ctx) :
    Demands q (fun h => ∀ a ∈ v.toList, Arrives q h k a) :=
  ⟨v.toList.map (k,·), by cases v <;> simp [Covers]⟩

private def fork (p : Checked) (q : CheckedProc) (site : Parallel.Site) (g : Standard.Ctx) :
    Demands q (fun h => Fork p q h site g) :=
  found (p.findProc? site.left.name) fun l => found (p.findProc? site.right.name) fun r =>
    let grants := cut q site.gate (l.decl.capabilities.entry.forkCut r.decl.capabilities.entry)
    found (Standard.rules.split grants g) fun _ =>
      both (localCheck _) <| both (localCheck _) <|
      both (outcomes fun a => outcomes fun b =>
        found (Standard.rules.join grants (exits l.decl a) (exits r.decl b)) (send (site.continuation a b)))
        (when (!q.decl.body[site.gate]?.any (·.totalFork)) (send site.unstarted g))

private def rule (p : Checked) (q : CheckedProc) (pc : Nat) (faulty : Std.HashSet String)
    (g : Standard.Ctx) (ins : Instr) : Demands q (fun h => Authorized p q pc h faulty g ins) := by
  unfold Authorized
  split
  · exact localCheck _
  · exact localCheck _
  · exact send _ _
  · rename_i op y n
    exact found (Standard.rules.prim (authority op) g) fun arms => both (possible y arms.1) (possible n arms.2)
  · rename_i name ts args ws y n
    exact found (p.findProc? name) fun target =>
      let grant := cut q pc target.decl.capabilities.entry.callCut
      found (Standard.rules.split grant g) fun frame =>
        both (localCheck _) <| both (localCheck _) <|
        both (outcomes fun ok => found (Standard.rules.join grant (exits target.decl ok) frame.2)
          (send (if ok then y else n))) (when (!ws.isEmpty) (send n g))
  · exact found (Parallel.site q pc).toOption fun site => fork p q site g
  · exact both (send _ _) (when _ (send _ _))

end Demands
private theorem arrives_iff {pc : Nat} :
    Arrives q held pc g ↔ pc < q.code.size ∧ held[pc]? = some g := by
  simp [Arrives,Found,grant_equal]

private def Extends (a b : Grants) := ∀ (pc : Nat) s, a[pc]? = some s → b[pc]? = some s

private def Initial (q : CheckedProc) (out : Grants) : Prop :=
  0 < q.code.size → Arrives q out 0 q.decl.capabilities.entry.model

private def Sites (p : Checked) (q : CheckedProc) (faults : Std.HashSet String) (seen out : Grants) :=
  ∀ pc ∈ List.range q.code.size, ∀ s ∈ seen[pc]?.toList, Found q.code[pc]? (Authorized p q pc out faults s)

/-- Any solution contains all the visited grants and all pending
    destinations. Finishing the pending edges justifies the entire prefix. -/
private structure Agenda (p : Checked) (q : CheckedProc) (faults : Std.HashSet String)
    (seen ideal : Grants) (todo : List Claim) : Prop where
  included : Extends seen ideal
  pending : Covers q ideal todo
  finish : ∀ out, Extends seen out → Covers q out todo → Initial q out ∧ Sites p q faults seen out

private theorem Agenda.skip (h : Agenda p q faults seen ideal ((pc,g)::todo)) (known : pc ∈ seen) :
    Agenda p q faults seen ideal todo := by
  obtain ⟨bound,hit⟩ := arrives_iff.mp (h.pending (pc,g) List.mem_cons_self)
  have k := h.included pc _ (getElem?_pos seen pc known)
  have cell : seen[pc]? = some g := (getElem?_pos seen pc known).trans (k.symm.trans hit)
  exact ⟨h.included,fun e he => h.pending e (.tail _ he),fun out yes more =>
    h.finish out yes (List.forall_mem_cons.mpr ⟨arrives_iff.mpr ⟨bound,yes pc g cell⟩,more⟩)⟩

private theorem Agenda.visit (h : Agenda p q faults seen ideal ((pc,g)::todo))
    (ok : Protocols p q ideal faults) (fresh : pc ∉ seen) (hi : pc < q.code.size) :
    Agenda p q faults (seen.insert pc g) ideal ((Demands.rule p q pc faults g q.code[pc]).edges ++ todo) := by
  obtain ⟨_,hit⟩ := arrives_iff.mp (h.pending (pc,g) List.mem_cons_self)
  obtain ⟨_,fetch,permit⟩ := ok.2.2 pc (List.mem_range.mpr hi) g (by simp [hit])
  cases Option.some.inj ((getElem?_pos q.code pc hi).symm.trans fetch)
  let demand := Demands.rule p q pc faults g q.code[pc]
  refine ⟨?_,Demands.both_iff.mpr ⟨(demand.exact permit).mpr permit,fun e he => h.pending e (.tail _ he)⟩,?_⟩
  · intro i s hs
    by_cases eq : pc = i
    · subst i; simp at hs; subst s; exact hit
    exact h.included i s (by simpa [Std.HashMap.getElem?_insert,eq] using hs)
  intro out seen' todo'
  obtain ⟨next,more⟩ := Demands.both_iff.mp todo'
  have now : Arrives q out pc g := arrives_iff.mpr ⟨hi,seen' pc g (by simp)⟩
  have prior : Extends seen out := by
    intro i s hs
    by_cases eq : pc = i
    · subst i; rw [Std.HashMap.getElem?_eq_none fresh] at hs; contradiction
    exact seen' i s (by simpa [Std.HashMap.getElem?_insert,eq])
  obtain ⟨start,safe⟩ := h.finish out prior (List.forall_mem_cons.mpr ⟨now,more⟩)
  refine ⟨start,?_⟩
  intro i hi' s hs
  by_cases eq : pc = i
  · subst i; simp at hs; subst s
    exact ⟨_,fetch,(demand.exact permit).mp next⟩
  exact safe i hi' s (by simpa [Std.HashMap.getElem?_insert,eq] using hs)

private def unknown (n : Nat) (seen : Grants) := States.missing (List.range n) seen.keys

private theorem fewer (fresh : pc ∉ seen) (hi : pc < n) :
    unknown n (seen.insert pc g) < unknown n seen := by
  have sub : seen.keys ⊆ (seen.insert pc g).keys := by
    intro i h
    simp [Std.HashMap.mem_keys,Std.HashMap.mem_insert,Std.HashMap.mem_keys.mp h]
  rcases States.missing_growth (List.range n) sub with same | lt
  · have := same pc (List.mem_range.mpr hi)
    simp [Std.HashMap.mem_keys,fresh] at this
  exact lt

def Principal (p : Checked) (q : CheckedProc) (faults : Std.HashSet String) (held : Grants) :=
  ∀ other, Protocols p q other faults → Protocols p q held faults ∧ Extends held other

private def walk (p : Checked) (q : CheckedProc) (faults : Std.HashSet String) (seen : Grants)
    (todo : List Claim) (valid : ∀ ideal, Protocols p q ideal faults → Agenda p q faults seen ideal todo) :
    {h // Principal p q faults h} :=
  match todo with
  | [] => ⟨seen,fun ideal ok =>
      let cursor := valid ideal ok
      ⟨⟨ok.1,cursor.finish seen (fun _ _ hs => hs) (by simp [Covers])⟩,cursor.included⟩⟩
  | (pc,g) :: rest =>
    if known : pc ∈ seen then walk p q faults seen rest (fun a ok => (valid a ok).skip known)
    else if hi : pc < q.code.size then
      let demands := Demands.rule p q pc faults g q.code[pc]
      walk p q faults (seen.insert pc g) (demands.edges ++ rest) (fun a ok => (valid a ok).visit ok known hi)
    else ⟨seen,fun a ok => (hi ((valid a ok).pending (pc,g) List.mem_cons_self).1).elim⟩
termination_by (unknown q.code.size seen,todo.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.left _ _ (fewer known hi)

def infer (p : Checked) (q : CheckedProc) (faults : Std.HashSet String) : {h // Principal p q faults h} :=
  let todo := if 0 < q.code.size then [(0,q.decl.capabilities.entry.model)] else []
  walk p q faults {} todo (by
    intro ideal ok
    have starts : ∀ held, Covers q held todo ↔ Initial q held := by
      intro held
      unfold todo
      split <;> simp_all [Covers,Initial]
    exact ⟨by simp [Extends],(starts ideal).mpr ok.2.1,fun out _ all => ⟨(starts out).mp all,by simp [Sites]⟩⟩)

theorem infer_iff : Protocols p q (infer p q faults).val faults ↔ ∃ h, Protocols p q h faults :=
  ⟨fun ok => ⟨_,ok⟩,fun ⟨h,ok⟩ => ((infer p q faults).property h ok).1⟩

private def grants (p : Checked) (faults : Std.HashSet String) : List CheckedProc → Std.HashMap String Grants
  | [] => {}
  | q :: rest => (grants p faults rest).insert q.decl.name (infer p q faults).val

private theorem grants_worker (distinct : (qs.map (·.decl.name)).Nodup) (mem : q ∈ qs) :
    (grants p faults qs)[q.decl.name]? = some (infer p q faults).val := by
  induction qs with
  | nil => contradiction
  | cons worker tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · simp [grants]
    obtain ⟨miss,ok⟩ := List.nodup_cons.mp distinct
    have ne : worker.decl.name ≠ q.decl.name := fun eq => miss (by dsimp; rw [eq]; exact List.mem_map_of_mem later)
    simpa [grants,Std.HashMap.getElem?_insert,ne] using ih ok later

def all (p : Checked) (faults : Std.HashSet String) :=
  if protocols p then grants p faults p.procs else {}

theorem supplied (on : protocols p) (names : (p.procs.map (·.decl.name)).Nodup) (member : q ∈ p.procs)
    (ok : ∃ held, Protocols p q held faulty) : Protocols p q ((all p faulty).getD q.decl.name {}) faulty := by
  have found := grants_worker (p:=p) (faults:=faulty) names member
  simp only [all,on,if_true,Std.HashMap.getD_eq_getD_getElem?,found,Option.getD_some]
  exact infer_iff.mpr ok

theorem replace (typed : WellTyped p root notes) :
    WellTyped p root {notes with grants := all p notes.faulty} := by
  refine ⟨typed.entry,typed.procedures,typed.records,typed.fields,typed.preservation,
    typed.permissions,typed.shared,?_,typed.atProc⟩
  intro active q mem
  have resolved := grants_worker (p := p) (faults := notes.faulty) typed.procedures mem
  simp only [all,active,if_true,Std.HashMap.getD_eq_getD_getElem?,resolved,Option.getD_some]
  exact infer_iff.mpr ⟨_,typed.grants active q mem⟩

theorem minimal (names : (p.procs.map (·.decl.name)).Nodup) (mem : q ∈ p.procs)
    (safe : protocols p → Protocols p q other faults) :
    ∀ (pc : Nat) ctx, ((all p faults).getD q.decl.name {})[pc]? = some ctx → other[pc]? = some ctx := by
  by_cases enabled : protocols p
  · have resolved := grants_worker (p := p) (faults := faults) names mem
    simp only [all,enabled,if_true,Std.HashMap.getD_eq_getD_getElem?,resolved,Option.getD_some]
    exact ((infer p q faults).property other (safe enabled)).2
  simp [all,enabled]

end Authority
end Vive.Core.Typing
