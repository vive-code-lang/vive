# Same-origin fixture: two equal empty descriptors, identical generation words.
proc fixture_siblings in - ok - err -
  locals home:buffer<word> a:slice<word> b:slice<word> p:Permit n:word late:LateAck@a notice:Receipt<Ack>@a done:Settled@a ready:Ready@a
  buffer.init home 0 ?
  slice.open a home 0 0 else no_a
  slice.open b home 0 0 else no_b
  set n 7
  pack p n
  pack late p
again:
  call decode_ack a 7 notice else again
  call late_ack a late notice done else again
  call recycle a done ready else closed
  call close_ready a ready -> closed closed
closed:
  drop b
  drop a
  drop home
  return ok
no_b:
  drop a
no_a:
  drop home
  return err
end
