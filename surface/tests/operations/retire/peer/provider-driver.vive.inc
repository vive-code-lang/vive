
proc scripted_run in generation:word value?:word ok = value err =
  locals home:buffer<word> slot:slice<word> ready:Ready@slot
  buffer.init home 1 ?
  slice.open slot home 0 0 else bad_home
  call fixture_ready slot generation ready else bad_slot
  call sink_gate slot ready value -> done bad_slot
done:
  drop slot
  drop home
  return ok
bad_slot:
  drop slot
bad_home:
  drop home
  return err
end
