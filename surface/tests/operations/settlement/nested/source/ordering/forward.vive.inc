pub proc fixture_finish(slot:slice<word>, ready:Ready@slot, first?:word, second?:word) ok slot first second err slot
  call finish slot ready first second ?
  return ok
end
