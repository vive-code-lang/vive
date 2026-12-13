import "workload.vive" (SwapBatch)

# The original power-of-two strategy checks occupancy even on a self-swap.
# Its internal fault edge requires disposable items.
fn deque_swap_control<T> [wrapping] edit q:Deque<T>, first second:word
  with edit q as cells head
    len := cells.len
    guard first < len, second < len
    mask := cells.capacity - 1
    left := (head + first) & mask
    right := (head + second) & mask
    if left == right
      slots.has cells left ?
      return
    slots.has cells right ?
    let held:T
    slots.take cells left held ?
    slots.move cells right cells left else broken
    slots.put cells right held else broken
    return
    broken:
    fault()

instantiate SwapBatch deque_swap_control deque_swap_remove_front deque_swap_remove_back
