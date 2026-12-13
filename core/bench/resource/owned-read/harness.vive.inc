
# mode 0 refuses submission, 1 is ordinary completion, 2 is ack first,
# 3 is target first, 4 submits a duplicate ack, 5 offers an old target tag,
# 6 runs at generation exhaustion, and 7 stops observing then resumes.
proc fixture_close(slot:slice<word>, ready:Ready@slot, observed?:word) ok slot observed err slot
  locals p:Permit
  unpack ready p
  unpack p observed
  return ok
end

pub proc probe(mode:word, gen:word, out?:word, noted?:word, advanced?:word, generation?:word) ok mode gen out noted advanced generation err mode gen
  locals home:buffer<word> slot:slice<word> data:buffer<word> ready:Ready@slot op:Read<Submitted>@slot both:Read<Both>@slot after:Read<AfterAck>@slot late:LateAck@slot done:Settled@slot target:Receipt<Target>@slot ack:Receipt<Ack>@slot tmp:word allow:word payload:word changed:word wrong:word mark:word recycled:word tracegen:word seen:word
  buffer.init home 0 ?
  slice.open slot home 0 0 else bad_home
  buffer.init data 1 else bad_slot
  set tmp 11
  buffer.put data tmp else bad_tmp
  call fixture_ready slot gen ready else bad_data
  set mark 0
  set recycled 0
  set tracegen 0
  set payload 23
  eq mode 0 else allow_start
  set allow 0
  jump start
allow_start:
  set allow 1
start:
  call submit slot ready data allow op -> started unsubmitted
unsubmitted:
  call fixture_close slot ready seen -> observed answer
started:
  eq mode 1 -> ordinary try_stale
try_stale:
  eq mode 5 else cancel_op
  xor wrong gen 1
stale_decode:
  call decode_target slot wrong target else stale_decode
  call target_alone slot op target payload data done -> completed refused_stale
refused_stale:
  add mark mark 1
ordinary:
  call decode_target slot gen target else ordinary
  call target_alone slot op target payload data done -> completed ordinary
cancel_op:
  call cancel slot op both else cancel_op
  eq mode 3 -> first_target other_cancel
other_cancel:
  eq mode 6 -> first_target first_ack
first_ack:
  call decode_ack slot gen ack else first_ack
  call acknowledge slot both ack after else first_ack
  eq mode 4 -> duplicate maybe_observe
duplicate:
  call decode_ack slot gen ack else duplicate
  call duplicate_ack slot after ack -> final_target noted_dup
noted_dup:
  add mark mark 1
  jump final_target
maybe_observe:
  eq mode 7 else final_target
  call stop_observing slot after -> resumed resumed
resumed:
  add mark mark 1
final_target:
  call decode_target slot gen target else final_target
  call target_after_ack slot after target payload data done -> completed final_target
first_target:
  call decode_target slot gen target else first_target
  call target_first slot both target payload data late else first_target
  eq mode 6 -> wait_ack overwrite
overwrite:
  set changed 77
  buffer.exchange data 0 changed else wait_ack
  eq changed 23 else wait_ack
  add mark mark 1
wait_ack:
  call decode_ack slot gen ack else wait_ack
  call late_ack slot late ack done -> completed wait_ack
completed:
  call recycle slot done ready -> reusable answer
reusable:
  set recycled 1
  call fixture_close slot ready seen -> observed answer
observed:
  set tracegen seen
  jump answer
answer:
  buffer.take data out else bad_data
  drop data
  drop slot
  drop home
  set noted mark
  set advanced recycled
  set generation tracegen
  return ok
bad_tmp:
  drop tmp
bad_data:
  drop data
bad_slot:
  drop slot
bad_home:
  drop home
  return err
end

# The reference CLI observes one word. The native entry returns all four together.
pub proc observe(mode:word, gen:word, component:word, out?:word) ok = out err =
  locals data:word mark:word reusable:word generation:word
  call probe mode gen data mark reusable generation else refused
  eq component 0 else next
  set out data
  return ok
next:
  eq component 1 else third
  set out mark
  return ok
third:
  eq component 2 else last
  set out reusable
  return ok
last:
  set out generation
  return ok
refused:
  return err
end
