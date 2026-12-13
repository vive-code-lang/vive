pub proc fixture_finish(slot:slice<word>, both:Read<Both>@slot, notice:Receipt<Target>@slot, observed?:word, late?:LateAck@slot) ok slot observed late err slot both
  locals data:buffer<word>
  call surface_finish slot both notice data late ?
  set observed 777
  buffer.exchange data 0 observed else release
release:
  drop data
  return ok
end
