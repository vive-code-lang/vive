proc fixture_finish in slot:slice<word> ready:Ready@slot first?:word second?:word ok slot first second err slot
  call surface_finish slot ready first second ?
  return ok
end
