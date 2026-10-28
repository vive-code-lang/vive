# Test-only issuer authority: append inside the provider's defining module.
import client.vive

private proc fixture_close in slot:slice<word> ready:Ready@slot next?:word ok slot next err slot
  locals p:Permit
  unpack ready p
  unpack p next
  return ok
end

proc fixture_observe in generation:word stale:word target_refused?:word value?:word ack_refused?:word recycled?:word next_generation?:word ok generation stale target_refused value ack_refused recycled next_generation err generation stale
  locals home:buffer<word> slot:slice<word> data:buffer<word> ready:Ready@slot op:Read<Submitted>@slot both:Read<Both>@slot late:LateAck@slot done:Settled@slot target:Receipt<Target>@slot ack:Receipt<Ack>@slot initial:word allow:word notice_gen:word mark:word observed:word ack_mark:word reuse:word next:word
  buffer.init home 0 ?
  slice.open slot home 0 0 else no_slot
  buffer.init data 1 else no_data
  set initial 73
  buffer.put data initial else no_initial
  call fixture_ready slot generation ready else no_ready
  set allow 1
  call submit slot ready data allow op -> submitted unsubmitted
unsubmitted:
  call close_ready slot ready -> no_ready no_ready
submitted:
  call cancel slot op both else submitted
  set mark 0
  set notice_gen generation
  eq stale 0 else stale_target
  jump receive_target
stale_target:
  xor notice_gen generation 1
receive_target:
  call decode_target slot notice_gen target else receive_target
  call fixture_finish slot both target data late -> received refused_target
refused_target:
  set mark 1
  set notice_gen generation
  jump receive_target
received:
  set observed 777
  buffer.exchange data 0 observed -> inspect_ack inspect_ack
inspect_ack:
  drop data
  set ack_mark 0
  xor notice_gen generation 1
wrong_ack:
  call decode_ack slot notice_gen ack else wrong_ack
  call late_ack slot late ack done -> settled refused_ack
refused_ack:
  set ack_mark 1
  set notice_gen generation
receive_ack:
  call decode_ack slot notice_gen ack else receive_ack
  call late_ack slot late ack done -> settled receive_ack
settled:
  call recycle slot done ready -> reusable retired
reusable:
  set reuse 1
  call fixture_close slot ready next -> answer no_next
no_next:
  set next 0
  jump answer
retired:
  set reuse 0
  set next 0
answer:
  drop slot
  drop home
  set target_refused mark
  set value observed
  set ack_refused ack_mark
  set recycled reuse
  set next_generation next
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
