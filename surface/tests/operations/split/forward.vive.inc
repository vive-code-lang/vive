# Same-origin test forwarder; it grants no constructor or host representation.
proc fixture_finish in slot:slice<word> both:Read<Both>@slot notice:Receipt<Target>@slot data?:buffer<word> late?:LateAck@slot ok slot data late err slot both
  call surface_finish slot both notice data late -> completed refused
completed:
  return ok
refused:
  return err
end
