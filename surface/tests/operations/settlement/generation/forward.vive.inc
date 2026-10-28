# Test-only same-origin call with an additional observed generation word.
proc fixture_finish in slot:slice<word> late:LateAck@slot notice:Receipt<Ack>@slot reused?:word following?:word ok slot reused following err slot late
  call finish slot late notice reused following ?
  return ok
end
