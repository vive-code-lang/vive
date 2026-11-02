  buffer.capacity pos base
  le total pos -> choose exact_or_spare
exact_or_spare:
  le pos 9223372036854775807 else exact
  add pos pos pos
  select.lt pos pos total total pos
  buffer.reserve base pos -> choose refused
exact:
  buffer.reserve base total else refused
