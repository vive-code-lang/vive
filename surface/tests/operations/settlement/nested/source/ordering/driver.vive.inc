# Append only inside the copied test provider; issuer authority stays private.
import "client.vive" (fixture_finish)

pub proc fixture_observe(first?:word, second?:word) ok first second err -
  locals home:buffer<word> slot:slice<word> ready:Ready@slot generation:word
  buffer.init home 0 ?
  slice.open slot home 0 0 else no_slot
  set generation 0
  call fixture_ready slot generation ready else no_ready
  drop generation
  call fixture_finish slot ready first second else refused
  drop slot
  drop home
  return ok
no_ready:
  drop generation
refused:
  drop slot
no_slot:
  drop home
  return err
end

pub proc fixture_pair(slot:slice<word>, left?:word, right?:word) ok slot left right err slot left right
  set left 7
  set right 11
  return ok
end
