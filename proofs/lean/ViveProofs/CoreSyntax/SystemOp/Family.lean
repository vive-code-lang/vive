-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.SystemOp.Command
import ViveProofs.CoreSyntax.Types.Expression

/-! Group verbs with the same operand roles. This inventory
    supplies the maintained EBNF and the exact arity of each
    System command. -/
namespace ViveProofs.CoreSyntax.SystemOp
open Types (Each)

structure Family where
  first : String
  tail : List String
  roles : List Role

def Family.verbs (f : Family) := f.first :: f.tail

def updates : Family := ⟨"set",["ctz","owner.new","owner.grow"],[.name,.value]⟩
def arithmetic : Family := ⟨"add",binaries.tail,[.name,.value,.value]⟩
def tests : Family := ⟨"eq",comparisons.tail,[.value,.value]⟩
def loads : Family := ⟨"owner.load",[],[.name,.name,.value]⟩
def stores : Family := ⟨"owner.store",[],[.name,.value,.value]⟩
def copies : Family := ⟨"copy",[],[.name,.decimal,.name,.decimal,.decimal]⟩
def pairs : Family := ⟨"move",["restore"],[.name,.name]⟩
def singles : Family := ⟨"release",["clear"],[.name]⟩
def saves : Family := ⟨"save",[],[.name,.decimal]⟩
def cleanups : Family := ⟨"cleanup",[],[]⟩

def others := [arithmetic,tests,loads,stores,copies,pairs,singles,saves,cleanups]
def families := updates :: others

def Command.family : Command → Family
  | .set .. | .ctz .. | .alloc .. | .grow .. => updates
  | .binary .. => arithmetic
  | .cmp .. => tests
  | .load .. => loads
  | .store .. => stores
  | .copy .. => copies
  | .move .. | .restore .. => pairs
  | .release .. | .clear .. => singles
  | .save .. => saves
  | .cleanup => cleanups

theorem Command.member (c : Command) : c.family ∈ families := by cases c <;> simp [family,families,others]

theorem Command.verb (c : Command) : c.opcode ∈ c.family.verbs := by
  cases c
  case binary op _ _ _ => exact binary_iff.mp ⟨op,rfl⟩
  case cmp op _ _ => exact cmp_iff.mp ⟨op,rfl⟩
  all_goals simp [opcode,family,Family.verbs,updates,loads,stores,copies,pairs,singles,saves,cleanups]

theorem Command.roles (c : Command) : c.fields.map Prod.fst = c.family.roles := by cases c <;> rfl

private theorem size (h : Each r xs ys) : ys.length = xs.length := by induction h <;> simp_all

private theorem paired (fields : List (Role × String)) :
    (∀ v ∈ fields, v.1.accepts v.2) ↔ Each Role.accepts (fields.map Prod.fst) (fields.map Prod.snd) := by
  induction fields with
  | nil => exact ⟨fun _ => .nil,fun _ => by simp⟩
  | cons v vs ih =>
    rw [List.forall_mem_cons,ih]
    exact ⟨fun h => .cons h.1 h.2,fun h => by cases h; constructor <;> assumption⟩

def Family.accepts (f : Family) (words : List String) :=
  ∃ tag ∈ f.verbs, ∃ args, words = tag::args ∧ Each Role.accepts f.roles args

theorem Command.accepted (c : Command) (ok : c.valid) : c.family.accepts c.words :=
  ⟨_,c.verb,_,rfl,c.roles ▸ (paired _).mp ok⟩

private theorem step {xs : List String} (h : xs.length = n+1) : ∃ a as_, xs = a::as_ ∧ as_.length = n := by
  cases xs with
  | nil => contradiction
  | cons a xs => exact ⟨a,xs,rfl,Nat.succ.inj h⟩

private theorem len1 {xs : List String} (h : xs.length = 1) : ∃ a, xs = [a] := by
  obtain ⟨a,_,rfl,empty⟩ := step h
  exact ⟨a,by rw [List.length_eq_zero_iff.mp empty]⟩

private theorem len2 {xs : List String} (h : xs.length = 2) : ∃ a b, xs = [a,b] := by
  obtain ⟨a,_,rfl,t⟩ := step h; obtain ⟨b,rfl⟩ := len1 t
  exact ⟨a,b,rfl⟩

private theorem len3 {xs : List String} (h : xs.length = 3) : ∃ a b c, xs = [a,b,c] := by
  obtain ⟨a,_,rfl,t⟩ := step h; obtain ⟨b,c,rfl⟩ := len2 t
  exact ⟨a,b,c,rfl⟩

private theorem len5 {xs : List String} (h : xs.length = 5) : ∃ a b c d e, xs = [a,b,c,d,e] := by
  obtain ⟨a,_,rfl,t⟩ := step h; obtain ⟨b,_,rfl,v⟩ := step t
  obtain ⟨c,d,e,rfl⟩ := len3 v
  exact ⟨a,b,c,d,e,rfl⟩

private theorem find {f : Family} (known : f ∈ families) (opcode : name ∈ f.verbs)
    (args : List String) (arity : args.length = f.roles.length) :
    ∃ cmd : Command, cmd.opcode = name ∧ cmd.family = f ∧ cmd.fields.map Prod.snd = args := by
  simp only [families,others,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨a,b,rfl⟩ := len2 arity
    simp [updates,Family.verbs] at opcode
    rcases opcode with rfl | rfl | rfl | rfl
    · exact ⟨.set a b,rfl,rfl,rfl⟩
    · exact ⟨.ctz a b,rfl,rfl,rfl⟩
    · exact ⟨.alloc a b,rfl,rfl,rfl⟩
    · exact ⟨.grow a b,rfl,rfl,rfl⟩
  · obtain ⟨a,b,c,rfl⟩ := len3 arity
    obtain ⟨op,rfl⟩ := binary_iff.mpr opcode
    exact ⟨.binary op a b c,rfl,rfl,rfl⟩
  · obtain ⟨a,b,rfl⟩ := len2 arity
    obtain ⟨op,rfl⟩ := cmp_iff.mpr opcode
    exact ⟨.cmp op a b,rfl,rfl,rfl⟩
  · obtain ⟨a,b,c,rfl⟩ := len3 arity
    simp [loads,Family.verbs] at opcode
    subst name
    exact ⟨.load a b c,rfl,rfl,rfl⟩
  · obtain ⟨a,b,c,rfl⟩ := len3 arity
    simp [stores,Family.verbs] at opcode
    subst name
    exact ⟨.store a b c,rfl,rfl,rfl⟩
  · obtain ⟨a,b,c,d,e,rfl⟩ := len5 arity
    simp [copies,Family.verbs] at opcode
    subst name
    exact ⟨.copy a b c d e,rfl,rfl,rfl⟩
  · obtain ⟨a,b,rfl⟩ := len2 arity
    simp [pairs,Family.verbs] at opcode
    rcases opcode with rfl | rfl
    · exact ⟨.move a b,rfl,rfl,rfl⟩
    · exact ⟨.restore a b,rfl,rfl,rfl⟩
  · obtain ⟨a,rfl⟩ := len1 arity
    simp [singles,Family.verbs] at opcode
    rcases opcode with rfl | rfl
    · exact ⟨.release a,rfl,rfl,rfl⟩
    · exact ⟨.clear a,rfl,rfl,rfl⟩
  · obtain ⟨a,b,rfl⟩ := len2 arity
    simp [saves,Family.verbs] at opcode
    subst name
    exact ⟨.save a b,rfl,rfl,rfl⟩
  · cases List.length_eq_zero_iff.mp arity
    simp [cleanups,Family.verbs] at opcode
    subst name
    exact ⟨.cleanup,rfl,rfl,rfl⟩

theorem form_iff : Form ws ↔ ∃ f ∈ families, f.accepts ws := by
  constructor
  · rintro ⟨cmd,rfl,ok⟩; exact ⟨_,cmd.member,cmd.accepted ok⟩
  · rintro ⟨f,mem,tag,verb,args,rfl,each⟩
    obtain ⟨cmd,rfl,rfl,rfl⟩ := find mem verb args (size each)
    exact ⟨cmd,rfl,(paired _).mpr (cmd.roles.symm ▸ each)⟩

end ViveProofs.CoreSyntax.SystemOp
