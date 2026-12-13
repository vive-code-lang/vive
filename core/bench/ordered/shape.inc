# The test runner appends this probe to an isolated copy of the B-tree module.
# It serializes the private representation only for independent invariant tests.
private proc shape_emit in out:mutbytes offset:word value:word ok = err =
  locals i:word b:word v:word
  set i 0
  set v value
again:
  lt i 4 else done
  and b v 255
  bytes.store out offset b else invalid
  shr v v 8
  add offset offset 1
  add i i 1
  jump again
done:
  return ok
invalid:
  return err
end

# Drive the same shape oracle with either public insertion API.
private proc shape_entry_insert in tree:BTreeMap<word,word> candidate:word incoming:word ok tree err =
  locals occupied:BTreeOccupied<word,word> resident:word vacant:BTreeVacant<word,word> key:word
  set key candidate
  call btree_entry<word,word> tree key occupied resident vacant -> already empty
already:
  call btree_occupied_close<word,word> occupied resident tree else broken_occupied
  return err
empty:
  call btree_vacant_insert<word,word> vacant incoming tree else unused
  drop candidate
  return ok
unused:
  call btree_vacant_close<word,word> vacant tree key else broken_vacant
  return err
broken_occupied:
  fault
broken_vacant:
  fault
end

private proc shape_step in tree:BTreeMap<word,word> api:word op:word key:word value:word status:word observed:word resident:word ok = err =
  locals k:word v:word pair:KeyValue<word,word> src:ref<BTreeMap<word,word>> needle:ref<word> payload:ref<word>
  set status 0
  set observed 4294967295
  set resident 4294967295
  eq op 0 -> insert choose
choose:
  eq op 1 -> remove read
insert:
  set k key
  set v value
  eq api 0 -> regular entry
regular:
  call btree_try_insert<word,word> tree k v -> inserted duplicate
entry:
  call shape_entry_insert tree k v -> inserted duplicate
inserted:
  set status 1
  return ok
duplicate:
  set observed v
  set resident k
  return ok
remove:
  call btree_take<word,word> tree key pair else done
  unpack pair resident observed
  set status 1
  return ok
read:
  eq api 0 -> read_word shared
read_word:
  call btree_copy<word,word> tree key v else done
  jump observed_value
shared:
  ref.local src tree
  ref.local needle key
  call btree_get<word,word> src needle payload else missing
  drop needle
  ref.word v payload
  drop payload
  drop src
observed_value:
  set status 1
  set observed v
done:
  return ok
missing:
  drop needle
  drop src
  return ok
end

proc shape_trace in ops:bytes out:mutbytes api:word result?:word ok ops out api result err ops out api
  locals tree:BTreeMap<word,word> nodes:owner entries:slots<KeyValue<word,word>> links:owner root:word top_node:word free_node:word top:word free:word i:word size:word pos:word op:word k:word hi:word v:word status:word obs:word stored:word n:word pair:ref<KeyValue<word,word>> field:ref<word> cap:word
  set cap 0
  call btree_init<word,word> tree cap else refused
  bytes.len size ops
  set i 0
  set pos 0
  set status 0
  set obs 0
  set stored 0
next:
  lt i size else inspect
  bytes.load op ops i else broken
  add i i 1
  bytes.load k ops i else broken
  add i i 1
  bytes.load hi ops i else broken
  add i i 1
  shl hi hi 8
  add k k hi
  bytes.load v ops i else broken
  add i i 1
  call shape_step tree api op k v status obs stored else broken
  call btree_len<word,word> tree n else broken
  call shape_emit out pos status else broken
  call shape_emit out pos obs else broken
  call shape_emit out pos stored else broken
  call shape_emit out pos n else broken
  drop n
  jump next
inspect:
  unpack tree nodes entries links root top_node free_node top free
  call shape_emit out pos root else invalid
  call shape_emit out pos top_node else invalid
  call shape_emit out pos free_node else invalid
  call shape_emit out pos top else invalid
  call shape_emit out pos free else invalid
  set i 0
node_words:
  lt i top_node else links_begin
  owner.load v nodes i else invalid
  call shape_emit out pos v else invalid
  add i i 1
  jump node_words
links_begin:
  set i 0
links_words:
  lt i top else items_begin
  owner.load v links i else invalid
  call shape_emit out pos v else invalid
  add i i 1
  jump links_words
items_begin:
  set i 0
items:
  lt i top else done
  slots.borrow pair entries i else missing
  ref.field field pair key
  ref.word k field
  drop field
  ref.field field pair value
  ref.word v field
  drop field
  drop pair
  set status 1
  jump output
missing:
  set k 0
  set v 0
  set status 0
output:
  call shape_emit out pos status else invalid
  call shape_emit out pos k else invalid
  call shape_emit out pos v else invalid
  add i i 1
  jump items
done:
  set result pos
  drop links
  drop entries
  drop nodes
  return ok
invalid:
  fault
broken:
  drop tree
refused:
  return err
end
