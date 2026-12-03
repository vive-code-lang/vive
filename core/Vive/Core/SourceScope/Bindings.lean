-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SourceScope.Names

/-! Lexical keys and their checked workers in source order. Renaming a
private declaration changes its internal name and preserves its lookup
under the original spelling in its defining module. -/
namespace Vive.Core.ProcedureScope

abbrev Key := String × String

def key (p : Proc) : Key := (p.origin, p.name)

private abbrev LocalMap := Std.HashMap Key Proc
private abbrev PublicMap := Std.HashMap String Proc

private structure Directory (ds : List Proc) (locals : LocalMap) (publics : PublicMap) : Prop where
  distinct : (ds.map key).Nodup
  each : ∀ d ∈ ds, locals[key d]? = some d
  domain : ∀ k d, locals[k]? = some d → k ∈ ds.map key
  exports : ∀ (n : String) d, publics[n]? = some d → d ∈ ds ∧ d.isPrivate = false

private theorem Directory.add {locals : LocalMap} {publics : PublicMap} (old : Directory ds locals publics) (fresh : locals.contains (key d) = false) :
    Directory (ds ++ [d]) (locals.insert (key d) d)
      (if !d.isPrivate then publics.insert d.name d else publics) := by
  have unused (p) (mem : p ∈ ds) : key d ≠ key p := by
    intro eq
    rw [eq, Std.HashMap.contains_eq_isSome_getElem?, old.each p mem] at fresh
    contradiction
  constructor
  · rw [List.map_append]
    refine List.pairwise_append.mpr ⟨old.distinct,by simp,?_⟩
    intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    have eq : b = key d := by simpa using hb
    rw [eq]
    exact (unused _ hp).symm
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp [Std.HashMap.getElem?_insert, unused _ hp, old.each _ hp]
    · simp [List.mem_singleton.mp hp]
  · intro k p hp
    rw [Std.HashMap.getElem?_insert] at hp
    split at hp
    · rename_i same
      simp [eq_of_beq same]
    · simp [old.domain _ _ hp]
  · intro n p hp
    have previous (present : publics[n]? = some p) : p ∈ ds ++ [d] ∧ p.isPrivate = false :=
      ⟨List.mem_append_left [d] (old.exports _ _ present).1, (old.exports _ _ present).2⟩
    split at hp
    · rename_i public
      rw [Std.HashMap.getElem?_insert] at hp
      split at hp
      · cases hp
        simpa using public
      · exact previous hp
    · exact previous hp

private abbrev DirectoryState := MProd LocalMap (MProd (Std.HashMap String String) (MProd PublicMap (Std.HashSet String)))

private theorem index_directory (done : index ds = .ok (scope,shared)) :
    scope.procs = ds ∧ Directory ds scope.locals scope.publics := by
  unfold index at done
  obtain ⟨state,loop,last⟩ := Result.bind_ok done
  have inv : Directory ([] ++ ds) state.fst state.snd.snd.fst := by
    refine scan_prefix (fun rows (s : DirectoryState) => Directory rows s.fst s.snd.snd.fst) ?_ ?_ loop
    · intro prior p s out old step
      dsimp at step
      split at step
      · contradiction
      · rename_i fresh
        simp only [Bool.or_eq_true,not_or] at fresh
        have add := old.add (d := p) (Bool.eq_false_iff.mpr fresh.1)
        split at step <;> split at step <;> cases step <;> refine ⟨_,rfl,?_⟩ <;> simpa [key, *] using add
    · constructor <;> simp
  obtain ⟨locals,names,pubs,sh⟩ := state
  cases last
  exact ⟨rfl,inv⟩

private def image (m : LocalMap) (d : Proc) := (m[key d]?).getD d

/-- The worker installed under a module's original spelling. -/
def installed (scope : ProcedureScope) (d : Proc) := image scope.locals d

structure Lexical (scope : ProcedureScope) (ds : List Proc) : Prop where
  distinct : (ds.map key).Nodup
  ordered : scope.procs = ds.map scope.installed
  each : ∀ d ∈ ds, scope.locals[key d]? = some (scope.installed d)
  domain : ∀ k d, scope.locals[k]? = some d → k ∈ ds.map key
  exported : ∀ (n : String) d, scope.publics[n]? = some d → d ∈ ds ∧ d.isPrivate = false
  public_eq : ∀ d ∈ ds, d.isPrivate = false → scope.installed d = d

theorem Lexical.resolve_self (h : Lexical scope ds) (mem : d ∈ ds) :
    scope.resolve d.origin d.name kind = .ok (scope.installed d) := by
  unfold resolve
  rw [show scope.locals[(d.origin,d.name)]? = _ from h.each d mem]
  rfl

theorem Lexical.resolves (h : Lexical scope ds) (ok : scope.resolve origin n kind = .ok d) :
    d ∈ scope.procs := by
  simp only [resolve, pure_bind] at ok
  rw [h.ordered]
  split at ok
  · rename_i q eq
    cases ok
    obtain ⟨p,hp,e⟩ := List.mem_map.mp (h.domain _ _ eq)
    exact List.mem_map.mpr ⟨p,hp,by simp [installed,image,e,eq]⟩
  · split at ok
    · rename_i q eq
      cases ok
      obtain ⟨hp,pub⟩ := h.exported _ _ eq
      exact List.mem_map.mpr ⟨_,hp,h.public_eq _ hp pub⟩
    · split at ok <;> contradiction

private structure Prefix (ds processed workers : List Proc) (m : LocalMap) : Prop where
  ordered : workers = processed.map (image m)
  each : ∀ d ∈ ds, m[key d]? = some (image m d)
  untouched : ∀ d ∈ ds, key d ∉ processed.map key → m[key d]? = some d
  domain : ∀ k d, m[k]? = some d → k ∈ ds.map key
  public_eq : ∀ d ∈ ds, d.isPrivate = false → image m d = d

private theorem Prefix.start (base : Directory ds m pubs) : Prefix ds [] [] m := by
  exact ⟨rfl,fun d h => by simp [image,base.each d h], fun d h _ => base.each d h,
    base.domain, fun d h _ => by simp [image,base.each d h]⟩

private theorem name_private (old : p.isPrivate = false) : assignName shared stable p i = p := by
  simp [assignName, old]

private theorem name_same (same : (assignName shared stable p i).name = p.name) :
    assignName shared stable p i = p := by
  have eq : assignName shared stable p i = {p with name := (assignName shared stable p i).name} := by
    unfold assignName
    split <;> first | rfl | split <;> rfl
  rwa [same] at eq

theorem distinct_images {ds : List α} {key : α → β} (distinct : (ds.map key).Nodup) (ha : a ∈ ds) (hb : b ∈ ds) (eq : key a = key b) :
    a = b := by
  induction ds with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp ha with ea | ma <;> rcases List.mem_cons.mp hb with eb | mb
    · exact ea.trans eb.symm
    · subst a; exact (out (List.mem_map.mpr ⟨b,mb,eq.symm⟩)).elim
    · subst b; exact (out (List.mem_map.mpr ⟨a,ma,eq⟩)).elim
    · exact ih nd ma mb

private theorem Prefix.push {next : LocalMap} (old : Prefix ds rows ws m)
    (distinct : (ds.map key).Nodup) (mem : p ∈ ds) (fresh : key p ∉ rows.map key)
    (pub : p.isPrivate = false → d = p)
    (put : ∀ (k : Key), next[k]? = if k = key p then some d else m[k]?) :
    Prefix ds (rows ++ [p]) (ws ++ [d]) next := by
  have here : image next p = d := by simp [image,put]
  have earlier : rows.map (image m) = rows.map (image next) := by
    apply List.map_congr_left
    intro x hx
    have diff : key x ≠ key p := fun e => fresh (List.mem_map.mpr ⟨x,hx,e⟩)
    simp [image,put,diff]
  constructor
  · simp [old.ordered,earlier,here]
  · intro x hx
    by_cases h : key x = key p
    · simp [image,put,h]
    · simpa [image,put,h] using old.each x hx
  · intro x hx h
    simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton,not_or] at h
    simp [put,h.2,old.untouched _ hx h.1]
  · intro k x h
    rw [put] at h
    split at h
    · subst k
      exact List.mem_map.mpr ⟨p,mem,rfl⟩
    · exact old.domain _ _ h
  · intro x hx public
    by_cases h : key x = key p
    · cases distinct_images distinct hx mem h
      exact here.trans (pub public)
    · simpa [image,put,h] using old.public_eq x hx public

private theorem Prefix.assign (old : Prefix ds rows ws m) (distinct : (ds.map key).Nodup)
    (mem : p ∈ ds) (fresh : key p ∉ rows.map key) :
    let d := assignName shared stable p i
    Prefix ds (rows ++ [p]) (ws ++ [d]) (if d.name != p.name then m.insert (key p) d else m) := by
  dsimp only
  refine old.push distinct mem fresh name_private ?_
  intro k
  split
  · by_cases h : k = key p
    · simp [h]
    · simp [Std.HashMap.getElem?_insert,h,Ne.symm h]
  · rename_i same
    have eq := name_same (by simpa using same)
    split
    · subst k
      rw [eq]
      exact old.untouched _ mem fresh
    · rfl

private abbrev RenameState := MProd (Std.HashSet String) (MProd (Array Proc) (MProd LocalMap (Std.HashMap String String)))

private def Renamed (ds : List Proc) (prior : List (Proc × Nat)) (s : RenameState) :=
  (∃ rest, prior.map Prod.fst ++ rest = ds) →
    Prefix ds (prior.map Prod.fst) s.snd.fst.toList s.snd.snd.fst

private theorem newer {ds prior : List Proc} (distinct : (ds.map key).Nodup)
    (h : prior ++ (p :: rest) = ds) : p ∈ ds ∧ key p ∉ prior.map key := by
  subst ds
  rw [List.map_append] at distinct
  refine ⟨by simp,fun mem => ?_⟩
  exact (List.pairwise_append.mp distinct).2.2 _ mem _ (by simp) rfl

theorem bind_lexical (done : bind ds stable = .ok scope) : scope.Lexical ds := by
  unfold bind at done
  obtain ⟨⟨initial,shared⟩,start,done⟩ := Result.bind_ok done
  obtain ⟨ps,dir⟩ := index_directory start
  dsimp only at done
  split at done
  · cases done
    have h := Prefix.start dir
    refine ⟨dir.distinct,?_,h.each,h.domain,dir.exports,h.public_eq⟩
    rw [ps]
    calc
      ds = ds.map id := by simp
      _ = ds.map scope.installed := List.map_congr_left (fun d hd => by simp [installed,image,dir.each d hd])
  · simp only [pure_bind] at done
    obtain ⟨s,loop,last⟩ := Result.bind_ok done
    have good : Renamed ds ([] ++ ds.zipIdx) s := by
      refine scan_prefix (Renamed ds) ?_ ?_ loop
      · intro prior pair state out ok step
        obtain ⟨p,i⟩ := pair
        have push (pref : ∃ rest, (prior ++ [(p,i)]).map Prod.fst ++ rest = ds) :
            let d := assignName shared stable p i
            let m := state.snd.snd.fst
            Prefix ds (prior.map Prod.fst ++ [p]) (state.snd.fst.toList ++ [d])
              (if d.name != p.name then m.insert (key p) d else m) := by
          obtain ⟨rest,h⟩ := pref
          have inside : prior.map Prod.fst ++ (p :: rest) = ds := by simpa using h
          obtain ⟨mem,fresh⟩ := newer dir.distinct inside
          exact (ok ⟨p :: rest,inside⟩).assign dir.distinct mem fresh
        dsimp at step
        split at step <;> split at step <;> try contradiction
        all_goals
          cases step
          refine ⟨_,rfl,fun pref => ?_⟩
          specialize push pref
          dsimp only at push
          split at push <;> try contradiction
          simpa [key,Array.push_toList] using push
      · exact fun _ => Prefix.start dir
    simp only [Renamed,List.nil_append,List.zipIdx_map_fst] at good
    specialize good ⟨[],List.append_nil _⟩
    obtain ⟨seen,linked,locals,locs⟩ := s
    cases last
    exact ⟨dir.distinct,good.ordered,good.each,good.domain,dir.exports,good.public_eq⟩

end Vive.Core.ProcedureScope
