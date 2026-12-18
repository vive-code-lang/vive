
import retire (report)

pub fn scripted_run(generation:word):word
  using home:buffer<word> := ..0
  buffer.reserve home 1 ?
  slot := home[..]
  ready := fixture_ready(edit slot, generation)
  tag, payload := report(slot, move ready, 0)
  guard tag == 0 && payload == 0
  return 73
