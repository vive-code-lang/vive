# Appended only in the client's defining module for this receiver.
proc fixture_forward in slot:slice<word> ready:Ready@slot tag?:word value?:word ok slot tag value err slot
  call surface_retire slot ready tag value -> returned trapped
returned:
  return ok
trapped:
  return err
end
