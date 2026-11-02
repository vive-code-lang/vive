proc heap_push_pop<T:ord> in heap:BinaryHeap<T> item:T ok = err =
  locals cells:buffer<T> n:word zero:word pos:word order:word candidate:ref<T> peak:ref<T>
  unpack heap cells
  buffer.len n cells
  eq n 0 -> done compare
compare:
  set zero 0
  buffer.borrow peak cells zero else refused
  ref.local candidate item
  ref.cmp order candidate peak
  drop candidate
  drop peak
  eq order 2 -> done exchange
exchange:
  buffer.exchange cells zero item else refused
  set pos 0
repair:
  call heap_sift_range<T> cells zero n pos -> done repair
done:
  pack heap cells
  return ok
refused:
  pack heap cells
  return err
end

proc heap_keep_smallest<T:ord> in heap:BinaryHeap<T> item:T limit:word ok heap limit err heap item limit
  locals n:word
  call heap_len<T> heap n else refused
  lt n limit -> grow full
grow:
  call heap_push<T> heap item else refused
  return ok
full:
  call heap_push_pop<T> heap item else refused
  drop item
  return ok
refused:
  return err
end

