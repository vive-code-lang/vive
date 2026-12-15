-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Origins
import Vive.Compiler.Correspondence.Traversal
import Vive.Core.Check
import Vive.Core.KeyLower.Requests
import Vive.Core.Keys.Generation
import Vive.Core.Reference.Provider.Invocation

/-! A named instance denotes its admitted instructions at the requested
types, with method bindings selected from the source and structural
keys generated in isolation. The entry can be inside a larger graph. -/
namespace Vive.Compiler.Correspondence.Selection
open Core Reference

/-- Check the generated library in isolation from the candidate workers. -/
def recipes (records : List Record) (entry : String) (rs : Requests) : Result Checked := do
  if rs.isEmpty then return {records, procs := []}
  let defs ← Keys.generate records rs (KeyLower.keySymbol entry)
  Core.check {records,procs := defs}

theorem recipes_checked (h : recipes records entry rs = .ok lib) (hit : lib.findProc? n = some q) :
    ∃ defs, Keys.generate records rs (KeyLower.keySymbol entry) = .ok defs ∧
      Core.check {records,procs := defs} = .ok lib := by
  unfold recipes at h
  split at h
  · cases Except.ok.inj h
    rw [Checked.findProc?_eq] at hit
    cases hit
  · exact Result.bind_ok h

/-- Rechecking can reorder nominal declarations. The named layouts,
    field order, grants, and ownership policies must survive. -/
abbrev Records (source placed : List Record) :=
  (∀ r ∈ source, placed.find? (·.name == r.name) = some r) ∧
  (∀ r ∈ placed, source.find? (·.name == r.name) = some r)

/-- Prepare the first-match lookup outside the per-record predicate. -/
private def containsAll (rs : List Record) (index : Analysis.NameIndex (Option Record)) :
    Decidable (∀ r ∈ rs, index.get r.name = some r) := inferInstance

@[inline] private local instance : Decidable (Records source placed) :=
  @instDecidableAnd _ _ (containsAll source (Analysis.NameIndex.first Record.name placed))
    (containsAll placed (Analysis.NameIndex.first Record.name source))

theorem Records.same (h : Records source placed) (n : String) :
    source.find? (·.name == n) = placed.find? (·.name == n) := by
  apply Option.ext
  intro r
  constructor <;> intro hit
  all_goals
    have name : r.name = n := by simpa using List.find?_some hit
    subst n
    have member := List.mem_of_find?_eq_some hit
  · exact h.1 r member
  · exact h.2 r member

structure Interpretation (src : Inputs) (linked graph : Checked) (named : Names) (root : String) where
  keys : Recipe
  generated : recipes src.records keys.entry keys.requests = .ok keys.library
  traversals : ∀ key ∈ keys.requests, Traversal.CheckedKey src.records graph keys key
  meaning : Checked
  records : Records src.records linked.records ∧ Records src.records graph.records
  origins : ∀ a ∈ meaning.procs, Origin ⟨src,linked,named,graph.byteData,keys⟩ a
  forward : Alignment.Certificate meaning graph root
  backward : Alignment.Certificate graph meaning root

abbrev Interpretation.context (cert : Interpretation src linked graph named root) : Context :=
  ⟨src,linked,named,graph.byteData,cert.keys⟩

/-- `keep` proposes the participating symbols, for example the library
workers below a forwarding client. Both alignment checks prove call
and callback closure from the requested root. `entry` only supplies
the generated key symbols' prefix. -/
def interpret (src : Inputs) (linked graph : Checked) (named : Names)
    (root entry : String) (keep : String → Bool := fun _ => true) :
    Result (Interpretation src linked graph named root) := do
  if records : Records src.records linked.records ∧ Records src.records graph.records then
    let requests ← KeyLower.requests linked (named.filterMap fun (i,n) => if keep n then some i else none)
    match generated : recipes src.records entry requests with
    | .error e => throw e
    | .ok library =>
      let keys := Recipe.mk entry requests library
      let valid ← Traversal.check src.records graph keys requests
      let context := Context.mk src linked named graph.byteData keys
      let names := graph.procs.filterMap fun q => if keep q.decl.name then some q.decl.name else none
      let workers ← names.mapM context.worker
      let meaning : Checked := {records := src.records,procs := workers.map Subtype.val,byteData := graph.byteData}
      have origins : ∀ a ∈ meaning.procs, Origin context a := by
        intro a h
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
        exact b.property
      return ⟨keys,generated,valid.down,meaning,records,origins,
        ← Alignment.certify meaning graph root, ← Alignment.certifyNames graph meaning names root⟩
  else throw "linked record layouts differ from the admitted declarations"

theorem interpret_names (done : interpret src linked graph named root entry keep = .ok cert) :
    cert.forward.names = cert.meaning.procs.map (·.decl.name) ∧
      cert.backward.names = (graph.procs.filterMap fun q => if keep q.decl.name then some q.decl.name else none) := by
  unfold interpret at done
  split at done <;> try contradiction
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  split at done <;> try contradiction
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  obtain ⟨_,_,done⟩ := Result.bind_ok done
  obtain ⟨_,left,done⟩ := Result.bind_ok done
  obtain ⟨_,right,done⟩ := Result.bind_ok done
  cases done
  exact ⟨Alignment.certify_names left,Alignment.certifyNames_eq right⟩

namespace Interpretation
variable (cert : Interpretation src linked graph named root)

theorem origin (hit : cert.meaning.findProc? n = some a) :
    a.decl.name = n ∧ Origin cert.context a := by
  rw [Checked.findProc?_eq] at hit
  exact ⟨by simpa using List.find?_some hit,cert.origins a (List.mem_of_find?_eq_some hit)⟩

theorem definition (inside : n ∈ cert.forward.names) (selected : instanceOf named n = some i) :
    ∃ raw a b, Original cert.context i raw a ∧ cert.meaning.findProc? n = some a ∧
      graph.findProc? n = some b ∧ Alignment.Body cert.meaning graph cert.forward.names a b := by
  obtain ⟨a,b,ha,hb,same⟩ := cert.forward.lookup n inside
  obtain ⟨name,h⟩ := cert.origin ha
  rcases h with ⟨j,raw,read⟩|⟨none,_⟩
  · have hi : instanceOf named n = some j := name ▸ read.selected
    cases Option.some.inj (hi.symm.trans selected)
    exact ⟨raw,a,b,read,ha,hb,same⟩
  · exact False.elim (by simp [name,context,selected] at none)

end Interpretation

/-- An invocation either returns its whole frame on an ordinary
edge, or reaches an explicit fault and unwinds. The caller observes
the resulting memory and the provider's final state in either case. -/
def Response (p : Checked) (proc : CheckedProc) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (args : Slots) (mem : Memory) (start : σ) (out : Option (Bool × Slots)) (final : Memory) (host : σ) :=
  ∃ r, Provider.Invocation p policy oracle proc args mem start r final host ∧ Link.outcome r = out

private theorem transfer (cert : Alignment.Certificate p q root)
    (src : p.findProc? root = some a) (dest : q.findProc? root = some b)
    (actual : Response p a policy oracle args mem start out final host) :
    Response q b policy oracle args mem start out final host := by
  obtain ⟨_,_,left,right,h⟩ := cert.lookup root cert.rootMem
  cases Option.some.inj (left.symm.trans src)
  cases Option.some.inj (right.symm.trans dest)
  unfold Response Provider.Invocation at *
  rw [←h.header.2.1]
  cases leaf : a.decl.nativeLeaf <;> rw [leaf] at actual
  · obtain ⟨_,run,ok⟩ := actual
    obtain ⟨_,got,eq⟩ := cert.run src dest leaf run
    exact ⟨_,got,eq.symm.trans ok⟩
  · exact actual

theorem Interpretation.response_iff (cert : Interpretation src linked graph named root)
    (before : cert.meaning.findProc? root = some a) (after : graph.findProc? root = some b) :
    Response cert.meaning a policy oracle args mem start out final host ↔
      Response graph b policy oracle args mem start out final host :=
  ⟨transfer cert.forward before after,transfer cert.backward after before⟩

end Vive.Compiler.Correspondence.Selection
