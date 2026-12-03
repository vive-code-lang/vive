-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Expansion

/-! After emission the worker at each generated position has the
    requested source substitution and closed nominal signature. Its
    provenance includes all requesting sites in queue order. Every
    position after the authored rows belongs to such a key. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Sequence finish_row)
open Persistence (Progress Recorded)

structure Emission (s : Instances) (row : Inferred) (f : CheckedFunction) : Prop where
  decl : f.decl = row.work.decl
  path : f.path = row.work.path
  origin : f.templateOrigin = s.origins[f.decl.name.text]?

theorem emitted (ok : Reads (Instances.emit s ts row) q f z) : Emission s row f := by
  unfold Instances.emit at ok
  obtain ⟨out, _, emit, ret⟩ := (reads_bind ..).mp ok
  have intro_ := finish_row emit
  cases ret
  exact ⟨intro_.decl, intro_.path, rfl⟩

def Attached (s : Instances) (fs : Array CheckedFunction) :=
  ∀ f ∈ fs, f.templateOrigin = s.origins[f.decl.name.text]?

theorem attached {s : Instances} (ok : Reads (s.rows.mapM (s.emit ts)) q fs z) : Attached s fs := by
  intro f mem
  obtain ⟨_,_,_,_,read⟩ := (Sequence.array ok).member (Array.mem_toList.mpr mem)
  exact (emitted read).origin

def Items (q : Problem) (s : Instances) (xs : List Inferred) (ys : List CheckedFunction) :=
  ∀ (i : Nat) r, xs[i]? = some r → ∃ f, ys[i]? = some f ∧ Emission s r f ∧ Recorded q f

private theorem emit_all (h : Sequence (Instances.emit s ts) xs q ys z) :
    Progress q z ∧ xs.length = ys.length ∧ Items z s xs ys := by
  induction h with
  | nil => exact ⟨.refl _,rfl,by simp [Items]⟩
  | cons read _ ih =>
    obtain ⟨more, len, each⟩ := ih
    have body := emitted read
    have value := (Persistence.emit_recorded read).grow more
    refine ⟨((Persistence.emit_keeps ..).success read).then more, by simp [len], ?_⟩
    intro i row mem
    cases i with
    | zero =>
      cases Option.some.inj mem
      exact ⟨_,rfl,body,value⟩
    | succ j => exact each j row mem

/-- The source, argument and lexical requests of a checked closed
    function. Its body is the precise authored substitution and its
    checked signature has the corresponding nominal positions. -/
structure Worker (env : TypeEnv) (ts : Table) (xs : List Occurrence) (k : Key) (name : String)
    (f : CheckedFunction) : Prop where
  found : ts[k.1]? = some (template ts k)
  numeric : (env.domain k.2).isSome = true
  path : f.path = (template ts k).path
  instance_ : Specialized env (template ts k) k.2 name f.decl
  types : PublishedTypes (template ts k) k.2 f
  origin : f.templateOrigin = some (metadata ts xs k)
  used : locations xs k ≠ []

theorem Worker.name {name : String} (w : Worker env ts log k name f) : f.decl.name.text = name := w.instance_.1.name

structure Published (env : TypeEnv) (base : Nat) (ts : Table) (xs : List Occurrence)
    (ns : Names) (fs : Array CheckedFunction) : Prop where
  numbered : Numbered ns
  count : fs.size = base + ns.size
  issued : ∀ k : Key, k ∈ ns ↔ Appears xs k
  worker : ∀ (k : Key) n, ns[k]? = some n →
    ∃ f, fs[base + suffix n]? = some f ∧ Worker env ts xs k n f

theorem Published.position (h : Published env base ts xs ns fs) (pos : base ≤ i) (found : fs[i]? = some f) :
    ∃ (k : Key) (n : String), ns[k]? = some n ∧ i = base + suffix n ∧ Worker env ts xs k n f := by
  have count := h.count
  have bound := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨k,n,hit,idx⟩ := h.numbered.covers (i-base) (by omega)
  obtain ⟨u,e,w⟩ := h.worker _ _ hit
  have eq : i = base + suffix n := by omega
  rw [← eq] at e
  cases Option.some.inj (e.symm.trans found)
  exact ⟨k,n,hit,eq,w⟩

/-- Two generated positions carrying the same name coincide. A
    repeated request shares the worker already at that position. -/
theorem Published.unique (h : Published env base ts xs ns fs) (lo : base ≤ i) (hi : base ≤ j)
    (first : fs[i]? = some a) (last : fs[j]? = some b) (same : a.decl.name.text = b.decl.name.text) : i = j := by
  obtain ⟨_,_,_,left,x⟩ := h.position lo first
  obtain ⟨_,_,_,right,y⟩ := h.position hi last
  rw [x.name, y.name] at same
  rw [left, right, same]

theorem Complete.publish (h : Complete base ts log s q) (pre : Progress q u)
    (read : Reads (s.rows.mapM (s.emit ts)) u fs z) :
    Published q.env base ts log s.names fs := by
  obtain ⟨steps, len, each⟩ := emit_all (Sequence.array read)
  have later := pre.then steps
  have table := h.2.registry
  have length : s.rows.size = fs.size := len
  refine ⟨table.numbered,length.symm.trans table.count,h.2.targets.used,?_⟩
  intro k n hit
  obtain ⟨row, mem, data⟩ := table.position _ _ hit
  simp only [Items, Array.getElem?_toList] at each
  obtain ⟨f, at_, shape, ready⟩ := each _ _ mem
  obtain ⟨header, num, sig, found, types⟩ := table.stored _ _ hit
  have name := data.name
  have actual : Persistence.header z f = sig := by
    apply get_of_hit
    rw [later.signatures, shape.decl, name, found]
  have final := types.grow later.store
  rw [← actual] at final
  obtain ⟨origin, used⟩ := h.origin_used hit
  refine ⟨f, at_, header, num, shape.path.trans data.1, by rw [shape.decl]; exact data.2,
    final.published ready, ?_, used⟩
  rw [shape.origin, shape.decl, name, origin]

end ViveProofs.Inference.Templates
