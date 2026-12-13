# Test-only same-origin access to the private client; no issuer authority.
pub proc fixture_finish(slot:slice<word>, late:LateAck@slot, notice:Receipt<Ack>@slot, reused?:word) ok slot reused err slot late
  call finish slot late notice reused ?
  return ok
end
