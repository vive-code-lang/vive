# Both logical indices must identify residents. Physical occupancy is checked
# before either resident changes, including for a swap with itself.
# This take/move/put control has an internal fault edge that needs a disposer.
pub proc deque_swap_control<T> in deq:Deque<T> first:word second:word ok = err =
  locals cells:slots<T> head:word len:word mask:word left:word right:word held:T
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
  eq left right -> same exchange
same:
  slots.has cells left -> done missing
exchange:
  slots.has cells right else missing
  slots.take cells left held else missing
  slots.move cells right cells left else broken
  slots.put cells right held else broken
done:
  pack deq cells head
  return ok
missing:
  pack deq cells head
  return err
broken:
  fault
end

