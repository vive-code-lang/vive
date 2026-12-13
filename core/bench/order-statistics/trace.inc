import std.binary_heap (BinaryHeap, heap_from_vector, heap_into_sorted_vector, heap_into_vector, vector_heap_sort_range)
import std.vector_sort (vector_sort_unstable)

# Included only in the isolated conformance build so both fallbacks can be
# forced even when the normal sample chooses a good pivot.
proc run_order<T:key>(vec:Vector<T>, op:word, nth:word, status:word) ok = err =
  locals first:word end:word heap:BinaryHeap<T>
  set status 1
  eq op 0 -> sort choose
choose:
  eq op 1 -> select other
other:
  buffer.len end vec
  set first 0
  eq op 2 -> heapsort more
more:
  eq op 3 -> deterministic heap_ops
heap_ops:
  eq op 6 -> subrange build_heap
subrange:
  shr first nth 32
  and end nth 4294967295
  jump heapsort
build_heap:
  call heap_from_vector<T> vec heap else refused
  eq op 4 -> raw sorted
raw:
  call heap_into_vector<T> heap vec -> done bad_heap
sorted:
  call heap_into_sorted_vector<T> heap vec -> done bad_heap
bad_heap:
  fault
sort:
  call vector_sort_unstable<T> vec -> done refused
select:
  call vector_select_nth<T> vec nth -> done refused
heapsort:
  call vector_heap_sort_range<T> vec first end -> done refused
deterministic:
  lt nth end else refused
  call rank_select_range<T> vec first end nth 0 -> done refused
done:
  return ok
refused:
  set status 0
  return ok
end

pub proc word_trace(src:bytes, op:word, nth:word, out:mutbytes, result?:word) ok = result err =
  locals vec:Vector<word> i:word n:word item:word ref:ref<word> status:word
  bytes.len n src
  buffer.init vec n else refused
  set i 0
fill:
  lt i n else order
  bytes.load item src i else bad
  buffer.put vec item else bad
  add i i 1
  jump fill
order:
  set status 0
  call run_order<word> vec op nth status else bad
  set i 0
observe:
  lt i n else done
  buffer.borrow ref vec i else bad
  ref.word item ref
  drop ref
  bytes.store out i item else bad
  add i i 1
  jump observe
done:
  set result status
  drop vec
  return ok
bad:
  drop vec
refused:
  return err
end

pub proc owner_trace(src:bytes, op:word, nth:word, out:mutbytes, result?:word) ok = result err =
  locals vec:Vector<owner> i:word n:word item:owner rank:word other:word status:word
  bytes.len n src
  buffer.init vec n else refused
  set i 0
fill:
  lt i n else order
  bytes.load rank src i else bad
  xor other rank 90
  owner.from item rank other else bad
  buffer.put vec item else held
  add i i 1
  jump fill
order:
  set status 0
  call run_order<owner> vec op nth status else bad
  set i n
observe:
  eq i 0 -> done pop
pop:
  sub i i 1
  buffer.take vec item else bad
  owner.load rank item 0 else held
  bytes.store out i rank else held
  drop item
  jump observe
done:
  set result status
  drop vec
  return ok
held:
  drop item
bad:
  drop vec
refused:
  return err
end
