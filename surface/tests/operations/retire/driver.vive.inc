# Appended only in the provider's defining module for this scripted receiver.
import client.vive

proc fixture_observe in generation:word tag?:word value?:word ok generation tag value err generation
  locals home:buffer<word> slot:slice<word> ready:Ready@slot
  buffer.init home 0 ?
  slice.open slot home 0 0 else no_slot
  call fixture_ready slot generation ready else no_ready
  call fixture_forward slot ready tag value -> returned trapped
returned:
  drop slot
  drop home
  return ok
trapped:
  drop slot
  drop home
  return err
no_ready:
  drop slot
no_slot:
  drop home
  return err
end
