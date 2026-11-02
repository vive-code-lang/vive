# Move the longer heap in its existing heap order into a shorter backing
# with sufficient capacity. Its displaced prefix becomes the remaining tail.
private proc heap_adopt_order<T> in base:buffer<T> tail:buffer<T> n:word ok = err =
  locals cur:compact<T> i:word item:T
  compact.open cur tail
  set i 0
prefix:
  lt i n else suffix
read:
  compact.next cur item -> exchange read
exchange:
  buffer.exchange base i item -> keep exchange
keep:
  compact.keep cur item -> advance keep
advance:
  add i i 1
  jump prefix
suffix:
  compact.next cur item -> put close
put:
  buffer.put base item -> suffix put
close:
  compact.close tail cur -> done close
done:
  return ok
end
