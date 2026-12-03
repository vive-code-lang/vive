-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Order

/-! At completion the recorded occurrences are exactly the actual
    queue, including requests made by specialized bodies. Each
    request has the unique domain forced for its variable. Keys,
    instance rows, origin lists and lexical targets all correspond
    to this same ordered sequence. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open Persistence (Across)
open ViveProofs.Parser (Reads Steps)
open ViveProofs.Effects.Generation (Queue step_iff resolve_extends)

def Arguments (q : Problem) (xs : List Occurrence) := ∀ c ∈ xs, Argument q c.request c.argument

theorem Arguments.next (h : Arguments q xs) (more : Argument q r a) (step : Across q z) (s : Instances) :
    Arguments z (xs ++ [issued s r a]) := by
  intro c mem
  rcases List.mem_append.mp mem with old | last
  · exact (h _ old).grow step
  · cases List.mem_singleton.mp last
    exact more.grow step

def Consumed (q : Problem) (n : Nat) (xs : List Occurrence) :=
  xs.map Occurrence.request = q.templateCalls.toList.take n

private theorem Consumed.next {q z : Problem} {s : Instances} (h : Consumed q s.cursor xs) (bound : s.cursor < q.templateCalls.size)
    (queue : Queue q z) : Consumed z (s.cursor+1) (xs ++ [issued s q.templateCalls[s.cursor] a]) := by
  obtain ⟨rest,eq⟩ := queue.ordered
  have b : s.cursor < q.templateCalls.toList.length := bound
  unfold Consumed at h ⊢
  rw [← eq, List.take_append_of_le_length (show s.cursor+1 ≤ q.templateCalls.toList.length from b),
    List.take_succ_eq_append_getElem b, List.map_append, h]
  rfl

structure Accounted (base : Nat) (ts : Table) (xs : List Occurrence) (plan : Instances) (q : Problem) : Prop where
  usable : Usable q
  arguments : Arguments q xs
  registry : Registered base ts q plan
  origins : Tracks ts xs plan
  targets : Links xs plan
  order : InOrder xs plan.names

theorem Accounted.empty (h : Usable q) (rows : Array Inferred) (ts : Table) :
    Accounted rows.size ts [] {rows} q :=
  ⟨h, by simp [Arguments], Registry.empty rows ts q, Tracks.empty .., Links.empty _, InOrder.empty⟩

private theorem walk (steps : Steps (fun s => Reads (Instances.step units ts s)) start q end_ z)
    (plans : Elaboration.Templates.collect units q.env pub = .ok ts)
    (h : Accounted base ts xs start q) (done_ : Consumed q start.cursor xs) :
    ∃ log, log.map Occurrence.request = z.templateCalls.toList ∧ Accounted base ts log end_ z := by
  induction steps generalizing xs with
  | done ok =>
    obtain ⟨bound, rfl, rfl⟩ := (step_iff ..).mp ok
    unfold Consumed at done_
    rw [List.take_of_length_le (Nat.le_of_not_gt bound)] at done_
    exact ⟨xs,done_,h⟩
  | more first _ ih =>
    obtain ⟨bound, step⟩ := (step_iff ..).mp first
    have moved := resolve_extends step
    have later := (Persistence.resolve step).across
    obtain ⟨ready, arg, chosen, action⟩ := resolve_issued plans h.usable (Array.getElem_mem bound) step
    have queue := done_.next (a := arg) bound moved.queue
    rw [← moved.advanced] at queue
    have data := action.registered chosen later h.registry
    have meta := action.tracks h.origins h.registry.numbered
    have links := action.links h.targets
    apply ih (by rw [later.env]; exact plans)
      ⟨ready, h.arguments.next chosen later _, data, meta, links, action.order h.targets h.order⟩ queue

def Complete (base : Nat) (ts : Table) (log : List Occurrence) (s : Instances) (q : Problem) :=
  log.map Occurrence.request = q.templateCalls.toList ∧ Accounted base ts log s q

theorem expanded (plans : Elaboration.Templates.collect units q.env pub = .ok ts) (h : Usable q)
    (ok : Reads (Pass.Recursion.loop (Instances.step units ts) {rows}) q end_ z) :
    ∃ log, Complete rows.size ts log end_ z :=
  walk ((ViveProofs.Parser.loop_iff _).mp ok) plans (.empty h rows ts) (by simp [Consumed])

theorem Complete.contains (h : Complete base ts log s q) (req : TemplateCall) :
    req ∈ q.templateCalls ↔ ∃ c ∈ log, c.request = req := by
  rw [← Array.mem_toList, ← h.1, List.mem_map]

/-- A key is needed when at least one actual request names this
    declaration and has this uniquely determined numeric argument. -/
def Needed (q : Problem) (k : Key) :=
  ∃ req ∈ q.templateCalls, req.template.text = k.1 ∧ Argument q req k.2

theorem Complete.allocated (h : Complete base ts log s q) (k : Key) :
    k ∈ s.names ↔ Needed q k := by
  rw [h.2.targets.used]
  constructor
  · rintro ⟨c, mem, rfl⟩
    exact ⟨c.request,(h.contains _).mpr ⟨c,mem,rfl⟩,rfl,h.2.arguments c mem⟩
  · rintro ⟨req, mem, name, arg⟩
    obtain ⟨c, inside, rfl⟩ := (h.contains _).mp mem
    exact ⟨c,inside,Prod.ext name (argument_unique (h.2.arguments _ inside) arg)⟩

theorem Complete.occurrence (h : Complete base ts log s q) (req : TemplateCall) (arg : Ty) (worker : String) :
    Occurrence.mk req arg worker ∈ log ↔
      req ∈ q.templateCalls ∧ Argument q req arg ∧ s.names[key req arg]? = some worker := by
  constructor
  · intro mem
    exact ⟨(h.contains _).mpr ⟨_, mem, rfl⟩, h.2.arguments _ mem, h.2.origins.named _ mem⟩
  · rintro ⟨req_, val, key_⟩
    obtain ⟨⟨call, a, name⟩, mem, rfl⟩ := (h.contains _).mp req_
    cases argument_unique (h.2.arguments _ mem) val
    cases Option.some.inj ((h.2.origins.named _ mem).symm.trans key_)
    exact mem

theorem Complete.origin_used {k : Key} (h : Complete base ts log s q) (hit : s.names[k]? = some n) :
    s.origins[n]? = some (metadata ts log k) ∧ locations log k ≠ [] := by
  have active : s.names[k]?.isSome := by simp [hit]
  exact ⟨h.2.origins.origin _ _ hit, (locations_used ..).mpr ((h.2.targets.used _).mp (by simpa using active))⟩

end ViveProofs.Inference.Templates
