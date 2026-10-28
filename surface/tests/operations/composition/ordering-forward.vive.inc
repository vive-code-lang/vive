# Independent fixed positional receiver: 10 * 100 + 20 must be 1020.
proc fixture_finish in slot:slice<word> both:Read<Both>@slot notice:Receipt<Target>@slot observed?:word late?:LateAck@slot ok slot observed late err slot both
  locals first:word second:word
  call surface_finish slot both notice first second late ?
  set observed first
  mul observed 100
  add observed second
  drop first
  drop second
  return ok
end
