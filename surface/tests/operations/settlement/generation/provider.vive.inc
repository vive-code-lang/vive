# Test-only observer appended in the provider's defining module. Read the actual
# stored generation and restore the same Ready duty; do not derive it from input.
pub proc fixture_read_generation(slot:slice<word>, ready:Ready@slot, value?:word) ok slot ready value err slot ready value
  locals p:Permit n:word
  unpack ready p
  unpack p n
  set value n
  pack p n
  pack ready p
  return ok
end
