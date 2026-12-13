pub proc fixture_finish(slot:slice<word>, both:Read<Both>@slot, notice:Receipt<Target>@slot, observed?:word, late?:LateAck@slot) ok slot observed late err slot both
  call surface_finish slot both notice observed late ?
  return ok
end
