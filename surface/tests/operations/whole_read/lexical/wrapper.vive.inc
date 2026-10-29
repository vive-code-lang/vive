# Test entry adapter: the original independent Core harness retains value.
# The isolated lexical plan specializes that word to zero internally.
proc finish_read in slot:slice<word> both:Read<Both>@slot target:Receipt<Target>@slot ack:Receipt<Ack>@slot value:word kind?:word payload?:word identity?:word receipt?:word ok slot value kind payload identity receipt err slot value
  call surface_finish_read slot both target ack kind payload identity receipt ?
  return ok
end
