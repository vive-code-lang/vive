# Observer adapter: Done remains 0. Scalar 73 belongs to this receiver only.
private proc surface_sink in slot:slice<word> ready:Ready@slot value?:word ok slot value err slot
  locals tag:word payload:word
  call surface_retire slot ready tag payload -> arrived trapped
arrived:
  eq payload 0 else invalid
  eq tag 0 -> success refused
refused:
  eq tag 1 else invalid
  drop tag
  drop payload
  return err
success:
  drop tag
  drop payload
  set value 73
  return ok
invalid:
  fault
trapped:
  return err
end

proc sink_gate in slot:slice<word> ready:Ready@slot value?:word ok slot value err slot
  call surface_sink slot ready value -> done refused
done:
  return ok
refused:
  return err
end
