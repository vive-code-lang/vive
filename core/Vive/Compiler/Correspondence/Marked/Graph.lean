-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Invocation
import Vive.Compiler.Correspondence.Marked.Body.Residents
import Vive.Compiler.Correspondence.Marked.Markers
import Vive.Compiler.Correspondence.Marked.Segment
import Vive.Compiler.Correspondence.Whole
import Vive.Core.ReferenceHistory

/-!
# All marked invocations in a selected graph

Read the archived source of every concrete worker. For each retained
owner-bearing body (or just the marked subset), validate the source protocol and the arities of incoming
calls. The graph theorem applies at a prepared call or reached return.
Its caller can still be suspended in the middle of a recursive call.
-/
namespace Vive.Compiler.Correspondence.Marked.Graph
open Core Reference

inductive Profile where
  | marked
  | owners

def Profile.includes (profile : Profile) (c : Expression.Source) :=
  match profile with
  | .marked => count c ≠ 0
  | .owners => count c ≠ 0 ∨ involves c = true

instance (profile : Profile) (c : Expression.Source) : Decidable (profile.includes c) := by
  cases profile <;> unfold Profile.includes <;> infer_instance

structure Member (catalog : Catalog) (named : Selection.Names) (p : Checked) (q : CheckedProc) (profile : Profile := .marked) : Prop where
  classified : ∃ a, Whole.read catalog named q.decl.name = .ok a
  eligible : ∀ {c}, Whole.read catalog named q.decl.name = .ok (some (.value c)) → profile.includes c →
    incomingArity p q = true ∧ Nonempty (Invocation.Certificate (selectProviders named c) q (some p))

structure Certificate (catalog : Catalog) (named : Selection.Names) (p : Checked) (profile : Profile := .marked) : Prop where
  covers : ∀ q ∈ p.procs, Member catalog named p q profile

structure Worker where
  name : String
  bindings : Nat
  method : Option String

/-- Keep the locations of the bindings even if an obligation fails. -/
structure Scan (P : Prop) where
  workers : List Worker
  checked : Result (PLift P)

private def worker (profile : Profile) (catalog : Catalog) (named : Selection.Names) (p : Checked) (q : CheckedProc) :
    Scan (Member catalog named p q profile) :=
  match found : Whole.read catalog named q.decl.name with
  | .error why => ⟨[],.error why⟩
  | .ok none | .ok (some (.framed _)) =>
    ⟨[],.ok ⟨⟨⟨_,found⟩,fun source => by rw [found] at source; cases source⟩⟩⟩
  | .ok (some (.value c)) =>
    if skip : ¬profile.includes c then
      ⟨[],.ok ⟨⟨⟨_,found⟩,fun source present => by
        rw [found] at source
        cases source
        exact (skip present).elim⟩⟩⟩
    else
      let result := Invocation.certify (selectProviders named c) q (some p)
      ⟨[⟨q.decl.name,count c,result.toOption.map (·.method)⟩],do
        if arity : incomingArity p q then
          let cert ← result
          return ⟨⟨⟨_,found⟩,fun source _ => by rw [found] at source; cases source; exact ⟨arity,⟨cert⟩⟩⟩⟩
        else throw "incoming call has a different arity"⟩

private def check (profile : Profile) (catalog : Catalog) (named : Selection.Names) (p : Checked) :
    (qs : List CheckedProc) → Scan (∀ q ∈ qs, Member catalog named p q profile)
  | [] => ⟨[],.ok ⟨by simp⟩⟩
  | q :: qs =>
    let here := worker profile catalog named p q
    let rest := check profile catalog named p qs
    ⟨here.workers ++ rest.workers,do
      let a ← here.checked.mapError fun why => s!"{q.decl.name}: {why}"
      let b ← rest.checked
      return ⟨List.forall_mem_cons.mpr ⟨a.down,b.down⟩⟩⟩

def scan (catalog : Catalog) (named : Selection.Names) (p : Checked)
    (profile : Profile := .marked) : Scan (Certificate catalog named p profile) :=
  let checked := check profile catalog named p p.procs
  ⟨checked.workers,checked.checked.map fun v => ⟨⟨v.down⟩⟩⟩

theorem Certificate.marked (cert : Certificate catalog named p .owners) : Certificate catalog named p :=
  ⟨fun q mem =>
    let worker := cert.covers q mem
    ⟨worker.classified, fun src present => worker.eligible src (.inl present)⟩⟩

/-- Reuse a successful graph proof for its marked subset. If a
broader obligation fails, check the marked workers independently. -/
def marked (all_ : Scan (Certificate catalog named p .owners)) : Scan (Certificate catalog named p) :=
  match all_.checked with
  | .error _ => scan catalog named p
  | .ok cert => ⟨all_.workers.filter (·.bindings > 0),.ok ⟨cert.down.marked⟩⟩

variable {policy : RunPolicy}

private theorem registered (origin : Started p policy oracle root args m₀ h₀ q actual before host ks)
    (here : root ∈ p.procs) : q ∈ p.procs := by
  cases origin with
  | root => exact here
  | child _ _ _ _ found => exact List.mem_of_find?_eq_some (Provider.resolved found)

private theorem inputs (origin : Started p policy oracle root args m₀ h₀ q actual before host ks)
    (here : root ∈ p.procs) (size : args.size = root.decl.args.length) (arity : incomingArity p q) :
    actual.size = q.decl.args.length := by
  cases origin with
  | root => exact size
  | child caller _ site prepared found =>
    obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp site
    have checked := Array.all_eq_true.mp (List.all_eq_true.mp arity _ (registered caller here)) _ bound
    have name := List.find?_some (Provider.resolved found)
    have named : q.decl.name = _ := beq_iff_eq.mp name
    simp [acceptsArity,same,named] at checked
    exact (prepare_size prepared).trans checked

/-- Every covered activation conforms at each observation with the
inputs of its actual dispatch, including while waiting for a reply. -/
theorem Certificate.everyObservation (cert : Certificate catalog named p profile)
    (here : root ∈ p.procs) (size : args.size = root.decl.args.length)
    (source : Whole.read catalog named q.decl.name = .ok (some (.value c))) (covered : profile.includes c)
    (origin : Started p policy oracle root args m₀ h₀ q actual before host ks)
    (body : Observes p policy oracle q 0 (entrySlots q actual) before host trace point mem h) :
    ∃ meaning : Invocation.Meaning, meaning.Read (selectProviders named c) p.records ∧
      meaning.Conforms ⟨entrySlots q actual,trace⟩ point := by
  obtain ⟨arity,⟨local_⟩⟩ := (cert.covers q (registered origin here)).eligible source covered
  exact ⟨_,local_.read,local_.conforms (inputs origin here size arity) body⟩

/-- The protocol holds for every compatible history of the current
invocation, with the arguments prepared by its actual caller. -/
theorem Certificate.everyReturn (cert : Certificate catalog named p profile)
    (here : root ∈ p.procs) (size : args.size = root.decl.args.length)
    (source : Whole.read catalog named q.decl.name = .ok (some (.value c))) (covered : profile.includes c)
    (origin : Started p policy oracle root args m₀ h₀ q actual before host ks)
    (body : History p policy oracle q 0 (entrySlots q actual) before host trace ok out mem h) :
    ∃ meaning : Invocation.Meaning, meaning.Read (selectProviders named c) p.records ∧
      meaning.Conforms ⟨entrySlots q actual,trace⟩ (.returned ok out) :=
  cert.everyObservation here size source covered origin body

private theorem Certificate.atPoint (cert : Certificate catalog named p profile)
    (here : root ∈ p.procs) (size : args.size = root.decl.args.length)
    (run : Provider.Prefix p policy oracle root args m₀ h₀ f ks m h)
    (source : Whole.read catalog named f.proc.decl.name = .ok (some (.value c))) (covered : profile.includes c)
    (now : Observes p policy oracle f.proc f.pc f.slots m h [] point m h) :
    ∃ actual before host trace, ∃ meaning : Invocation.Meaning,
      Started p policy oracle root args m₀ h₀ f.proc actual before host ks ∧
      Observes p policy oracle f.proc 0 (entrySlots f.proc actual) before host trace point m h ∧
      meaning.Read (selectProviders named c) p.records ∧ meaning.Conforms ⟨entrySlots f.proc actual,trace⟩ point := by
  obtain ⟨_,_,_,_,start,segment⟩ := Active.ofPrefix run
  have body := segment.observes now
  obtain ⟨_,found,ok⟩ := cert.everyObservation here size source covered start body
  exact ⟨_,_,_,_,_,start,body,found,ok⟩

/-- At every return reached from a selected root, the completed exchanges
of a retained marked worker follow its own source protocol. This applies
to both exits, at any call depth, on any finite serial machine prefix. -/
theorem Certificate.atReturn (cert : Certificate catalog named p profile)
    (here : root ∈ p.procs) (size : args.size = root.decl.args.length)
    (run : Provider.Prefix p policy oracle root args m₀ h₀ f ks m h)
    (source : Whole.read catalog named f.proc.decl.name = .ok (some (.value c))) (covered : profile.includes c)
    (fetch : f.proc.code[f.pc]? = some (.ret ok)) :
    ∃ actual before host trace, ∃ meaning : Invocation.Meaning,
      Started p policy oracle root args m₀ h₀ f.proc actual before host ks ∧
      History p policy oracle f.proc 0 (entrySlots f.proc actual) before host trace ok f.slots m h ∧
      meaning.Read (selectProviders named c) p.records ∧
      meaning.Conforms ⟨entrySlots f.proc actual,trace⟩ (.returned ok f.slots) :=
  cert.atPoint here size run source covered (.ret fetch)

/-- Every prepared call in a reached marked worker has the source
arguments of a lexical call or the exact owner of the next terminal.
This applies before the child or provider has answered. -/
theorem Certificate.atRequest (cert : Certificate catalog named p profile)
    (here : root ∈ p.procs) (size : args.size = root.decl.args.length)
    (run : Provider.Prefix p policy oracle root args m₀ h₀ f ks m h)
    (source : Whole.read catalog named f.proc.decl.name = .ok (some (.value c))) (covered : profile.includes c)
    (fetch : f.proc.code[f.pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall f.slots xs ws = .ok (some (given,parents))) :
    ∃ actual before host trace, ∃ meaning : Invocation.Meaning,
      Started p policy oracle root args m₀ h₀ f.proc actual before host ks ∧
      Observes p policy oracle f.proc 0 (entrySlots f.proc actual) before host trace (.request name given) m h ∧
      meaning.Read (selectProviders named c) p.records ∧
      meaning.Conforms ⟨entrySlots f.proc actual,trace⟩ (.request name given) :=
  cert.atPoint here size run source covered (.request fetch prepared)

/-- A reached nominal drop is the concrete release specified at this
point of the worker's lexical loan or cleanup protocol. -/
theorem Certificate.atRelease (cert : Certificate catalog named p profile)
    (here : root ∈ p.procs) (size : args.size = root.decl.args.length)
    (run : Provider.Prefix p policy oracle root args m₀ h₀ f ks m h)
    (source : Whole.read catalog named f.proc.decl.name = .ok (some (.value c))) (covered : profile.includes c)
    (fetch : f.proc.code[f.pc]? = some (.step op y n)) (mark : releaseAt f.proc op = some slot)
    (available : liveAt f.slots slot = .ok v) :
    ∃ actual before host trace, ∃ meaning : Invocation.Meaning,
      Started p policy oracle root args m₀ h₀ f.proc actual before host ks ∧
      Observes p policy oracle f.proc 0 (entrySlots f.proc actual) before host trace
        (.request .release #[f.slots[slot]!]) m h ∧
      meaning.Read (selectProviders named c) p.records ∧
      meaning.Conforms ⟨entrySlots f.proc actual,trace⟩ (.request .release #[f.slots[slot]!]) :=
  cert.atPoint here size run source covered (.release fetch mark available)

end Vive.Compiler.Correspondence.Marked.Graph
