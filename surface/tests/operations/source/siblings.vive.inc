# Append to the unmodified protocol only in this issuer-authorized test module.
# Adapted from Core's owned-read exclusion control; both views are empty.
proc siblings in out?:word ok out err -
  locals home:buffer<word> a:slice<word> b:slice<word> data:buffer<word> one:word ready:Ready@a op:Read<Submitted>@a tag:Receipt<Target>@a done:Settled@a
  buffer.init home 0 ?
  slice.open a home 0 0 else no_a
  slice.open b home 0 0 else no_b
  buffer.init data 1 else no_data
  set one 1
  buffer.put data one else bad_one
  set one 1
issue:
  call fixture_ready a one ready else issue
offer:
  call submit a ready data one op else offer
target:
  call decode_target a one tag else target
  call target_alone a op tag one data done else target
  call recycle a done ready -> close finish
close:
  call close_ready a ready -> finish finish
finish:
  buffer.take data out else bad
  drop data
  drop b
  drop a
  drop home
  return ok
bad_one:
  drop one
bad:
  drop data
no_data:
  drop b
no_b:
  drop a
no_a:
  drop home
  return err
end
