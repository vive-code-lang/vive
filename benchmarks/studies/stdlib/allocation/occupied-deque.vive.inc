
# Both logical indices must identify residents. Physical occupancy is checked
# before either resident changes, including for a swap with itself.
proc deque_swap<T> in deq:Deque<T> first:word second:word ok = err =
  locals cells:slots<T> head:word len:word mask:word left:word right:word
  unpack deq cells head
  slots.len len cells
  lt first len else missing
  lt second len else missing
  slots.capacity mask cells
  sub mask mask 1
  add left head first
  and left left mask
  add right head second
  and right right mask
  slots.swap cells left right else missing
  pack deq cells head
  return ok
missing:
  pack deq cells head
  return err
end

private proc deque_swap_remove_end<T> in deq:Deque<T> index:word front:word item?:T ok = item err =
  locals cells:slots<T> head:word len:word mask:word target:word edge:word next_head:word
  unpack deq cells head
  slots.len len cells
  lt index len else missing
  slots.capacity mask cells
  sub mask mask 1
  add target head index
  and target target mask
  eq front 0 -> back first
first:
  set edge head
  add next_head head 1
  and next_head next_head mask
  jump remove
back:
  sub edge len 1
  add edge head edge
  and edge edge mask
  set next_head head
remove:
  eq target edge -> take exchange
exchange:
  slots.swap cells target edge else missing
take:
  slots.take cells edge item else missing
  pack deq cells next_head
  return ok
missing:
  pack deq cells head
  return err
end

proc deque_swap_remove_front<T> in deq:Deque<T> index:word item?:T ok = item err =
  locals front:word
  set front 1
  call deque_swap_remove_end<T> deq index front item ?
  return ok
end

proc deque_swap_remove_back<T> in deq:Deque<T> index:word item?:T ok = item err =
  locals front:word
  set front 0
  call deque_swap_remove_end<T> deq index front item ?
  return ok
end
