-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Program

/-! The table read by the source annotation checker contains exactly
    the origin records of the allocated keys. All requesting sites
    for one key select the same worker, and sharing a worker implies
    equality of both the defining name and the nominal domain. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

abbrev Origins := Std.HashMap String TemplateOrigin

private def put (m : Origins) (f : CheckedFunction) : Origins :=
  match f.templateOrigin with
  | some o => m.insert f.decl.name.text o
  | none => m

private def Writes (k : String) (f : CheckedFunction) := f.decl.name.text = k ∧ f.templateOrigin.isSome = true

private theorem write (m : Origins) (h : Writes k f) : (put m f)[k]? = f.templateOrigin := by
  obtain ⟨rfl, ok⟩ := h
  obtain ⟨_, eq⟩ := Option.isSome_iff_exists.mp ok
  simp [put, eq]

private theorem other (m : Origins) (h : ¬Writes k f) : (put m f)[k]? = m[k]? := by
  cases orig : f.templateOrigin with
  | none => simp [put, orig]
  | some o =>
    have ne : f.decl.name.text ≠ k := fun e => h ⟨e, by simp [orig]⟩
    simp [put,orig,Std.HashMap.getElem?_insert,ne]

private theorem restored {k : String} (fs : List CheckedFunction) (m : Origins)
    (consistent : ∀ f ∈ fs, Writes k f → f.templateOrigin = v)
    (available : m[k]? = v ∨ ∃ f ∈ fs, Writes k f) : (fs.foldl put m)[k]? = v := by
  induction fs generalizing m with
  | nil => simpa using available
  | cons f fs ih =>
    apply ih (put m f) (fun _ mem => consistent _ (.tail _ mem))
    by_cases h : Writes k f
    · exact .inl ((write m h).trans (consistent _ (.head _) h))
    rw [other m h]
    rcases available with initial | ⟨g, mem, wrote⟩
    · exact .inl initial
    · rcases List.mem_cons.mp mem with rfl | tail
      · exact (h wrote).elim
      · exact .inr ⟨g, tail, wrote⟩

theorem Report.instances {out : CheckedModule} (h : Report units ws ts pub first s q log out.functions) (n : String) :
    out.instances[n]? = s.origins[n]? := by
  change (out.functions.foldl put {})[n]? = _
  rw [← Array.foldl_toList]
  apply restored
  · exact fun f m seen => (h.origins f (Array.mem_toList.mp m)).trans (congrArg (fun k : String => s.origins[k]?) seen.1)
  cases origin : s.origins[n]? with
  | none => exact .inl (by simp)
  | some o =>
    obtain ⟨k, hit⟩ := h.complete.2.origins.only _ _ origin
    obtain ⟨f, at_, made⟩ := h.published.worker _ _ hit
    obtain ⟨b, rfl⟩ := Array.getElem?_eq_some_iff.mp at_
    exact .inr ⟨_, Array.mem_toList.mpr (Array.getElem_mem b), made.name, by simp [made.origin]⟩

theorem Report.origin_iff {out : CheckedModule} (h : Report units ws ts pub first s q log out.functions)
    (n : String) (o : TemplateOrigin) :
    out.instances[n]? = some o ↔ ∃ k : Key, s.names[k]? = some n ∧ metadata ts log k = o := by
  rw [h.instances]
  constructor
  · intro val
    obtain ⟨k, hit⟩ := h.complete.2.origins.only n o val
    exact ⟨k, hit, Option.some.inj ((h.complete.origin_used hit).1.symm.trans val)⟩
  · rintro ⟨k, hit, rfl⟩
    exact (h.complete.origin_used hit).1

theorem Complete.same_worker (h : Complete base ts log s q) (left : a ∈ log) (right : b ∈ log) :
    a.worker = b.worker ↔ a.request.template.text = b.request.template.text ∧ a.argument = b.argument := by
  have x := h.2.origins.named a left
  have y := h.2.origins.named b right
  constructor
  · intro eq
    rw [eq] at x
    exact Prod.mk.inj (h.2.registry.numbered.unique _ _ _ x y)
  · rintro ⟨decl,ty⟩
    have k : a.key = b.key := Prod.ext decl ty
    rw [k] at x
    exact Option.some.inj (x.symm.trans y)

theorem Report.worker_iff (h : Report units ws ts pub first s q log fs) (k : Key) :
    Needed q k ↔ ∃ n f, fs[ws.size + suffix n]? = some f ∧ Worker first.env ts log k n f := by
  rw [← h.complete.allocated]
  constructor
  · intro mem
    have some_ : s.names[k]?.isSome := by simpa using mem
    obtain ⟨n, hit⟩ := Option.isSome_iff_exists.mp some_
    exact ⟨n, h.published.worker k n hit⟩
  · rintro ⟨_,_,_,w⟩
    exact (h.published.issued k).mpr ((locations_used ..).mp w.used)

/-- One processed call has a checked worker at its generated position,
    and appears among the requests stored in the module’s origin table. -/
theorem Report.request {out : CheckedModule} (h : Report units ws ts pub first s q log out.functions)
    (member : req ∈ q.templateCalls) :
    ∃ a n f origin, Argument q req a ∧ out.functions[ws.size + suffix n]? = some f ∧
      Worker first.env ts log (key req a) n f ∧ out.instances[n]? = some origin ∧ location req ∈ origin.requests := by
  obtain ⟨c, mem, rfl⟩ := (h.complete.contains _).mp member
  have arg := h.complete.2.arguments _ mem
  have known_ := h.complete.2.origins.named _ mem
  obtain ⟨f,pos,worker⟩ := h.published.worker _ _ known_
  have origin := (h.origin_iff ..).mpr ⟨_,known_,rfl⟩
  refine ⟨c.argument, c.worker, f, _, arg, pos, worker, origin, ?_⟩
  change location c.request ∈ (locations log c.key).toArray
  apply Array.mem_toList.mp
  change location c.request ∈ locations log c.key
  exact List.mem_filterMap.mpr ⟨c, mem, by simp⟩

/-- Read the ordered list of distinct keys from the actual requests.
    Its length counts the generated workers, and each position gives
    the exact name and contract of the corresponding emitted worker. -/
theorem Report.workers (h : Report units ws ts pub first s q log fs) :
    fs.size = ws.size + (ordered log).length ∧
    ∀ (i : Nat) k, (ordered log)[i]? = some k →
      ∃ f, fs[ws.size + i]? = some f ∧ Worker first.env ts log k (generated k.1 i) f := by
  have order := h.complete.2.order
  refine ⟨by rw [order.count]; exact h.published.count, ?_⟩
  intro i k read
  have range := (List.getElem?_eq_some_iff.mp read).1
  rw [order.count] at range
  obtain ⟨j,n,val,idx⟩ := h.published.numbered.covers i range
  have old := order.position _ _ val
  rw [idx,read] at old
  cases Option.some.inj old
  obtain ⟨l,_,rfl⟩ := h.published.numbered.source _ _ val
  rw [suffix_generated] at idx
  subst l
  simpa only [suffix_generated] using h.published.worker _ _ val

end ViveProofs.Inference.Templates
