# Both zero-length views have equal bounds and the same backing allocation.
# Their lexical identities still differ. Ready belongs to a, never b.
import client.vive

proc fixture_siblings in generation:word tag?:word value?:word ok generation tag value err generation
  locals home:buffer<word> a:slice<word> b:slice<word> ready:Ready@a
  buffer.init home 0 ?
  slice.open a home 0 0 else no_a
  slice.open b home 0 0 else no_b
  call fixture_ready a generation ready else no_ready
  call fixture_forward a ready tag value -> returned trapped
returned:
  drop b
  drop a
  drop home
  return ok
trapped:
  drop b
  drop a
  drop home
  return err
no_ready:
  drop b
no_b:
  drop a
no_a:
  drop home
  return err
end
