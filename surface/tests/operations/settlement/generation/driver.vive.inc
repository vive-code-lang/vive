# Test-only issuer authority: append inside the provider's defining module.
import "client.vive" (fixture_finish)

pub proc fixture_observe(generation:word, stale:word, ack_refused?:word, reused?:word, following?:word) ok generation stale ack_refused reused following err generation stale
  locals home:buffer<word> slot:slice<word> data:buffer<word> ready:Ready@slot op:Read<Submitted>@slot both:Read<Both>@slot late:LateAck@slot target:Receipt<Target>@slot ack:Receipt<Ack>@slot initial:word allow:word notice_gen:word mark:word reuse:word nextgen:word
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
receive_target:
  call decode_target slot generation target else receive_target
  call target_first slot both target 0 data late else receive_target
  drop data
  set mark 0
  set notice_gen generation
  eq stale 0 else stale_ack
  jump receive_ack
stale_ack:
  xor notice_gen generation 1
receive_ack:
  call decode_ack slot notice_gen ack else receive_ack
  call fixture_finish slot late ack reuse nextgen -> answer refused
refused:
  set mark 1
  set notice_gen generation
  jump receive_ack
answer:
  drop slot
  drop home
  set ack_refused mark
  set reused reuse
  set following nextgen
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
