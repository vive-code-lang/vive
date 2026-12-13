# Test instrumentation inside the provider's defining module, never a Surface grant.
import client (fixture_target, fixture_ack, fixture_recycle)

proc fixture_pending(slot:slice<word>, both:Read<Both>@slot, ack:Receipt<Ack>@slot, value?:word, identity?:word, unused?:word) ok = value identity unused err =
  locals p:Permit data:buffer<word> resident:ref<word> n:word a:word
  unpack both p data
  buffer.borrow resident data 0 else missing
  ref.word value resident
  drop resident
  unpack p n
  set identity n
  pack p n
  unpack ack a
  set unused a
  pack ack a
  pack both p data
  return ok
missing:
  pack both p data
  return err
end

proc fixture_late(slot:slice<word>, late:LateAck@slot, identity?:word) ok = identity err =
  locals p:Permit n:word
  unpack late p
  unpack p n
  set identity n
  pack p n
  pack late p
  return ok
end

proc fixture_close(slot:slice<word>, ready:Ready@slot, identity?:word) ok slot identity err slot identity
  locals p:Permit n:word
  unpack ready p
  unpack p n
  set identity n
  return ok
end

pub proc fixture_observe(generation:word, target_generation:word, ack_generation:word, path?:word, backing_word?:word, live_identity_generation?:word, unused_ack_generation?:word) ok generation target_generation ack_generation path backing_word live_identity_generation unused_ack_generation err generation target_generation ack_generation
  locals home:buffer<word> slot:slice<word> data:buffer<word> resident:ref<word> ready:Ready@slot op:Read<Submitted>@slot both:Read<Both>@slot late:LateAck@slot done:Settled@slot target:Receipt<Target>@slot ack:Receipt<Ack>@slot initial:word allow:word route:word value:word identity:word unused:word discarded:word
  buffer.init home 0 ?
  slice.open slot home 0 0 else no_slot
  buffer.init data 1 else no_data
  set initial 99
  buffer.put data initial else no_initial
  call fixture_ready slot generation ready else no_ready
  set allow 1
  call submit slot ready data allow op -> submitted unsubmitted
unsubmitted:
  call close_ready slot ready -> no_ready no_ready
submitted:
  call cancel slot op both else submitted
issue_target:
  call decode_target slot target_generation target else issue_target
issue_ack:
  call decode_ack slot ack_generation ack else issue_ack
  call fixture_target slot both target data late -> received refused_target
refused_target:
  call fixture_pending slot both ack value identity unused else refused_target
  set route 0
  drop ack
repair_target:
  call decode_target slot generation target else repair_target
  call target_first slot both target 0 data late else repair_target
  jump repair_ack
received:
  buffer.borrow resident data 0 else received
  ref.word value resident
  drop resident
  set unused 0
  call fixture_ack slot late ack done -> acknowledged refused_ack
refused_ack:
  call fixture_late slot late identity else refused_ack
  set route 1
  jump repair_ack
acknowledged:
  call fixture_recycle slot done ready -> reusable retired
reusable:
  call fixture_close slot ready identity -> observed_ready observed_ready
observed_ready:
  set route 2
  jump answer
retired:
  set identity 0
  set route 3
  jump answer
repair_ack:
  call decode_ack slot generation ack else repair_ack
  call late_ack slot late ack done else repair_ack
  call recycle slot done ready -> close_repair answer
close_repair:
  call fixture_close slot ready discarded -> answer answer
answer:
  drop data
  drop slot
  drop home
  set path route
  set backing_word value
  set live_identity_generation identity
  set unused_ack_generation unused
  return ok
no_initial:
  drop initial
no_ready:
  drop data
no_data:
  drop slot
no_slot:
  drop home
  return err
end
