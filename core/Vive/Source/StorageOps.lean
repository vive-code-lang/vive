-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex

/-! Operand roles of typed storage instructions. The first word
    chooses a family. Byte-field access and optional arguments
    can give a verb several source forms. -/
namespace Vive.Source.StorageOp

inductive Role where
  | name | tag | place | word | integer | width | lane | truth | member | layout | view
  deriving DecidableEq, Repr

structure Family where
  name : String
  others : List String
  args : List Role
  extra : Option Role

def Family.verbs (f : Family) := f.name::f.others

inductive Group where
  | word | integer | lane | float | data | reference | byte | array | buffer | slot
  deriving DecidableEq

structure Section where
  group : Group
  first : Family
  more : List Family

def Section.label (s : Section) : String :=
  match s.group with
  | .word => "storage-word-op"
  | .integer => "storage-integer-op"
  | .lane => "storage-lane-op"
  | .float => "storage-float-op"
  | .data => "storage-data-op"
  | .reference => "storage-reference-op"
  | .byte => "storage-byte-op"
  | .array => "storage-array-op"
  | .buffer => "storage-buffer-op"
  | .slot => "storage-slot-op"

def Section.families (s : Section) := s.first :: s.more

def family (name : String) (verbs : List String) (args : List Role) (extra : Option Role := none) : Family :=
  ⟨name,verbs,args,extra⟩

def wordOps : Section where
  group := .word
  first := family "set" [] [.place,.word]
  more := [
    family "clz" ["ctz"] [.place,.word],
    family "sext" [] [.place,.word,.width],
    family "sar" [] [.place,.word,.word,.width],
    family "divmod" [] [.place,.place,.word,.word],
    family "add" ["sub","mul","mulhi","and","or","xor","shl","shr"] [.place,.word,.word],
    family "eq" ["lt","le"] [.word,.word],
    family "select.nz" [] [.place,.word,.word,.word],
    family "select.eq" ["select.lt","select.le"] [.place,.word,.word,.word,.word]]

def integerOps : Section where
  group := .integer
  first := family "int.set" ["int.cast","int.bits","int.neg"] [.place,.integer]
  more := [
    family "int.add" ["int.sub","int.mul","int.div","int.rem"] [.place,.integer,.integer],
    family "int.wrap_add" ["int.wrap_sub","int.wrap_mul"] [.place,.integer,.integer],
    family "int.and" ["int.or","int.xor","int.shift_left","int.shift_right","int.shl","int.shr"]
      [.place,.integer,.integer],
    family "int.eq" ["int.lt","int.le"] [.place,.integer,.integer]]

def laneOps : Section where
  group := .lane
  first := family "lane.splat" ["lane.widen_lo","lane.widen_hi","lane.reduce_add"] [.place,.word,.lane]
  more := [
    family "lane.add" ["lane.sub","lane.mul","lane.add_sat","lane.sub_sat"]
      [.place,.word,.word,.lane],
    family "lane.min" ["lane.max","lane.absdiff","lane.avg","lane.avg_up"] [.place,.word,.word,.lane],
    family "lane.shl" ["lane.shr","lane.pack","lane.dot"] [.place,.word,.word,.lane]]

def floatOps : Section where
  group := .float
  first := family "fp.from_bits" ["fp.of_word"] [.place,.word]
  more := [
    family "fp.from_bits" [] [.place,.word,.word],
    family "fp.bits" ["fp.convert","fp.neg","fp.sqrt"] [.place,.place],
    family "fp.add" ["fp.sub","fp.mul","fp.div"] [.place,.place,.place],
    family "fp.fma" [] [.place,.place,.place,.place]]

def dataOps : Section where
  group := .data
  first := family "clear" ["release","drop"] [.place]
  more := [
    family "move" ["dup"] [.place,.place],
    family "bool-set" [] [.place,.truth],
    family "bool-eq" ["bool-word","str-eq"] [.place,.place],
    family "bool-xor" [] [.place,.place,.place],
    family "u8.from_word" [] [.place,.word],
    family "u8.to_word" [] [.place,.place],
    family "pack" ["unpack"] [.place] (some .place),
    family "inject" ["case"] [.place,.tag] (some .place),
    family "value.hash" ["value.eq"] [.place,.place],
    family "value.cmp" [] [.place,.place,.place],
    family "field" [] [.place,.place,.member],
    family "len" [] [.place,.place],
    family "get" [] [.place,.place,.word]]

def referenceOps : Section where
  group := .reference
  first := family "borrow.place" [] [.place,.view] (some .name)
  more := [
    family "read.place" [] [.place,.place] (some .name),
    family "ref.local" ["ref.u8","ref.word","ref.len","ref.hash"] [.place,.place],
    family "ref.field" [] [.place,.place,.name],
    family "ref.cmp" ["ref.eq"] [.place,.place,.place],
    family "ref.load" [] [.place,.place,.word],
    family "cell.new" ["cell.take","cell.from_buffer","cell.borrow"] [.place,.place],
    family "cell.borrow" [] [.place,.place,.word]]

def byteOps : Section where
  group := .byte
  first := family "owner.new" ["owner.grow"] [.place,.word]
  more := [
    family "owner.from" [] [.place] (some .word),
    family "owner.len" ["span.len"] [.place,.place],
    family "bytes.len" [] [.place,.view],
    family "owner.load" ["span.load"] [.place,.place,.word],
    family "bytes.load" [] [.place,.view,.word],
    family "owner.store" ["bytes.store"] [.place,.word,.word],
    family "span.open" [] [.place,.place,.word,.word],
    family "bytes.window" [] [.place,.view,.word,.word],
    family "bytes.window" [] [.place,.view,.word,.word,.word,.word,.word],
    family "bytes.read" [] [.place,.view,.word,.layout],
    family "slice.read" [] [.place,.place,.word,.layout],
    family "bytes.read" [] [.place,.view,.member],
    family "bytes.write" [] [.place,.word,.layout,.word],
    family "bytes.write" [] [.place,.member,.word],
    family "bytes.equal" [] [.place,.view,.view]]

def arrayOps : Section where
  group := .array
  first := family "view.open" ["view.int_bytes","slice.open"] [.place,.place,.word,.word]
  more := [
    family "view.project" [] [.place,.place,.word] (some .name),
    family "array.begin" [] [.place],
    family "array.open" ["array.close","prefix.put","prefix.take"] [.place,.place],
    family "view.len" ["array.len","array.fill","slice.len","slice.view"] [.place,.place],
    family "slice.table" [] [.place,.place] (some .place),
    family "view.read" ["array.get","slice.get"] [.place,.place,.word],
    family "view.write" ["array.exchange","prefix.exchange","slice.exchange"] [.place,.word,.place],
    family "slice.find_byte" ["slice.rfind_byte","slice.equal"] [.place,.place,.place],
    family "slice.swap" [] [.place,.word,.word],
    family "slice.reverse" [] [.place]]

def bufferOps : Section where
  group := .buffer
  first := family "buffer.init" ["buffer.reserve","buffer.shrink_to"] [.place,.word]
  more := [
    family "buffer.len" ["buffer.capacity","buffer.put","buffer.take","buffer.from_cell","buffer.extend_from_slice"]
      [.place,.place],
    family "buffer.borrow" [] [.place,.place,.word],
    family "buffer.exchange" ["buffer.repeat","buffer.extend_to"] [.place,.word,.place],
    family "buffer.swap" ["buffer.extend_within","buffer.reverse_range"] [.place,.word,.word],
    family "buffer.copy_within" [] [.place,.word,.word,.word],
    family "buffer.copy_from_slice" ["buffer.fill"] [.place,.word,.word,.place],
    family "buffer.release_empty" [] [.place],
    family "compact.open" ["compact.len","compact.close","compact.last"] [.place,.place],
    family "compact.open" [] [.place,.place,.word],
    family "compact.next" ["compact.next_back","compact.keep"] [.place,.place]]

def slotOps : Section where
  group := .slot
  first := family "slots.prepare" ["slots.init","slots.reserve","slots.has"] [.place,.word]
  more := [
    family "slots.claim" ["slots.mask","slots.borrow"] [.place,.place,.word],
    family "slots.fill" [] [.place,.place,.place],
    family "slots.cancel" ["slots.finish","slots.len","slots.capacity"] [.place,.place],
    family "slots.find" [] [.place,.place,.word,.word],
    family "slots.put" ["slots.take"] [.place,.word,.place],
    family "slots.exchange_field" [] [.place,.word,.name,.place],
    family "slots.release_empty" [] [.place],
    family "slots.rotate" ["slots.move_within"] [.place,.word,.word,.word],
    family "slots.move" [] [.place,.word,.place,.word]]

def moreOps := [integerOps,laneOps,floatOps,dataOps,referenceOps,byteOps,arrayOps,bufferOps,slotOps]

def sections := wordOps :: moreOps

private def entries (ss : List Section) :=
  ss.flatMap fun s => s.families.flatMap fun f => f.verbs.map (·,s)

private def lookup (ss : List Section) : Analysis.NameIndex (Option Section) :=
  ⟨fun key => ((entries ss).find? (·.1 == key)).map Prod.snd⟩

@[inline] private def foldVerbs (ss : List Section) (init : α) (visit : α → String → Section → α) :=
  ss.foldl (fun m s => s.families.foldl (fun a f =>
    f.verbs.foldl (fun t key => visit t key s) a) m) init

private def indexed (ss : List Section) : Analysis.NameIndex (Option Section) :=
  let count := foldVerbs ss 0 (fun n _ _ => n+1)
  let table := foldVerbs ss (.emptyWithCapacity count) Std.HashMap.insertIfNew
  ⟨fun key => table[key]?⟩

@[csimp] private theorem lookup_eq : lookup = indexed := by
  funext ss
  unfold lookup indexed
  congr 1
  funext key
  rw [← Analysis.Associations.lookup_indexBy Prod.fst Prod.snd]
  rw [show (entries ss).length = (entries ss).foldl (fun n _ => n + 1) 0 by simp]
  simp only [Analysis.Associations.indexBy,entries,List.flatMap,List.foldl_flatten,List.foldl_map,foldVerbs]

/-- All arities of a spelling belong to the same grammar section. -/
def catalog := lookup sections

def roles? (forms : List Family) (arity : Nat) : Option (List Role) := do
  let form ← forms.find? fun f => f.args.length == arity || (f.extra.isSome && f.args.length < arity)
  return form.args ++ form.extra.elim [] (List.replicate (arity-form.args.length))

def operandRoles (command : String) (arity : Nat) : Array Role :=
  let forms := (catalog.get command).elim [] (fun s => s.families.filter (·.verbs.contains command))
  ((roles? forms arity).getD []).toArray

def group? (key : String) : Option Group := (catalog.get key).map Section.group

theorem group_mem (hit : group? key = some group) :
    ∃ s ∈ sections, s.group = group ∧ ∃ f ∈ s.families, key ∈ f.verbs := by
  unfold group? catalog lookup at hit
  simp only [Option.map_map] at hit
  obtain ⟨row,found,rfl⟩ := Option.map_eq_some'.mp hit
  have named := List.find?_some found
  have mem := List.mem_of_find?_eq_some found
  simp only [entries,List.mem_flatMap,List.mem_map] at mem
  obtain ⟨s,hs,f,hf,k,hk,rfl⟩ := mem
  exact ⟨s,hs,rfl,f,hf,eq_of_beq named ▸ hk⟩

def isVerb (key : String) : Bool := (group? key).isSome

theorem isVerb_iff : isVerb key ↔ ∃ s ∈ sections, ∃ f ∈ s.families, key ∈ f.verbs := by
  simp [isVerb, group?, catalog, lookup, entries]

end Vive.Source.StorageOp
